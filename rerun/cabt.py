import modal

app = modal.App("cabt")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
src = modal.Volume.from_name("cab11")
dat = modal.Volume.from_name("cabdata")
VOLS = {"/s": src, "/d": dat}
SHA = {"rs17": "4b9732560e7ad403120a62be41f9d82093ba63e88645eff206fa42db5a8c79eb", "fp": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f"}


def _chunk17(spec):
    """Test of the rs17 scanner on a finished run.  spec = {"run": "t10", "kit": "m10", "i": job index}.
    Runs job i of the kit's plan with rs17, fingerprints the records with fp (order-free), keeps no records,
    and writes one small status file.  The return value is small."""
    import subprocess, os, hashlib, json, time
    def sha(p):
        return hashlib.sha256(open(p, "rb").read()).hexdigest()
    for n, srcp, flags in (("rs17", "/s/c12/rs17.c", ["-O3", "-march=native"]), ("fp", "/s/src/fp.c", ["-O3"])):
        out = "/tmp/" + n
        if not os.path.exists(out):
            if sha(srcp) != SHA[n]:
                raise RuntimeError("source %s has the wrong checksum" % srcp)
            r = subprocess.run(["gcc"] + flags + ["-o", out + ".tmp", srcp, "-lm"], capture_output=True, text=True)
            if r.returncode:
                raise RuntimeError("compile of %s failed: %s" % (n, r.stderr[-400:]))
            os.replace(out + ".tmp", out)
    st = "/d/%s/status/%05d.json" % (spec["run"], spec["i"])
    try:
        dat.reload()
    except Exception:
        pass
    if os.path.exists(st):
        return {"i": spec["i"], "skipped": True}
    kit = "/s/kit/" + spec["kit"]
    cfg = json.load(open(kit + "/config.json"))
    plan = json.load(open(kit + "/plan.json"))
    job = plan["jobs"][spec["i"]]
    o = "/tmp/o_%d.bin" % spec["i"]
    t0 = time.time(); r0 = os.times()
    p = subprocess.run(["/tmp/rs17", "job", str(cfg["N"]), o, str(cfg["K"]), cfg["bitmap_path"]] + [str(v) for v in job] + ["22"],
                       capture_output=True, text=True, env=dict(os.environ, RS_STAT="1"))
    r1 = os.times()
    if p.returncode:
        raise RuntimeError("rs17 rc %d: %s" % (p.returncode, p.stderr[-300:]))
    v = p.stdout.strip().splitlines()[-1].split()
    c = dict(zip(v[0::2], v[1::2]))
    q = subprocess.run(["/tmp/fp", o], capture_output=True, text=True, check=True).stdout.split()
    fp = {"n": int(q[1]), "s1": int(q[3]), "s2": int(q[5]), "x": int(q[7])}
    os.remove(o)
    host = ""
    try:
        for ln in open("/proc/cpuinfo"):
            if ln.startswith("model name"):
                host = ln.split(":", 1)[1].strip(); break
    except Exception:
        pass
    res = {"i": spec["i"], "job": job, "counters": c, "fp": fp, "user_s": r1.children_user - r0.children_user,
           "wall_s": round(time.time() - t0, 2), "stderr": p.stderr.strip()[-80:], "cpu": host}
    os.makedirs(os.path.dirname(st), exist_ok=True)
    with open(st + ".tmp", "w") as f:
        json.dump(res, f)
    os.replace(st + ".tmp", st)
    dat.commit()
    return {"i": spec["i"], "n": fp["n"]}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=1024, timeout=21600, retries=2, max_containers=3000, scaledown_window=10, restrict_modal_access=True)
def chunk17(spec):
    return _chunk17(spec)


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=4096, timeout=43200, retries=2, max_containers=20, scaledown_window=10, nonpreemptible=True, restrict_modal_access=True)
def chunk17np(spec):
    """The same job on a container that is not preempted (for the few long jobs that kept being restarted)."""
    return _chunk17(spec)


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def total17(run, kit):
    """Add up the status files of a test run and compare with the audit of the first run of that kit."""
    import os, json
    from concurrent.futures import ThreadPoolExecutor
    dat.reload()
    plan = json.load(open("/s/kit/%s/plan.json" % kit))
    n = len(plan["jobs"])
    d = "/d/%s/status" % run
    have = sorted(f for f in os.listdir(d) if f.endswith(".json")) if os.path.isdir(d) else []
    def rd(f):
        return json.load(open(os.path.join(d, f)))
    with ThreadPoolExecutor(32) as ex:
        R = list(ex.map(rd, have))
    M = (1 << 64) - 1
    fp = {"n": 0, "s1": 0, "s2": 0, "x": 0}
    cnt = {}; user = 0.0; seen = set(); bad = 0; cpus = {}
    for r in R:
        if r["job"] != list(plan["jobs"][r["i"]]) or r["i"] in seen:
            bad += 1; continue
        seen.add(r["i"])
        fp["n"] += r["fp"]["n"]; fp["s1"] = (fp["s1"] + r["fp"]["s1"]) & M; fp["s2"] = (fp["s2"] + r["fp"]["s2"]) & M; fp["x"] ^= r["fp"]["x"]
        user += r["user_s"]; cpus[r.get("cpu", "")] = cpus.get(r.get("cpu", ""), 0) + 1
        for k, v in r["counters"].items():
            try:
                cnt[k] = cnt.get(k, 0) + (float(v) if ("." in v or "e" in v) else int(v))
            except Exception:
                pass
        s = r.get("stderr", "")
        if "pruned_lattices" in s:
            cnt["pruned_lattices"] = cnt.get("pruned_lattices", 0) + int(s.split("pruned_lattices")[1].split()[0])
    out = {"run": run, "kit": kit, "jobs": n, "closed": len(seen), "bad": bad, "fp": fp, "user_seconds": round(user, 1),
           "counters": {k: cnt[k] for k in ("raw_pairs", "live_rows", "systems", "lattices_E", "lattices_C", "empty", "points", "quadruples", "unique_records", "pruned_lattices", "prep_s", "lattice_s") if k in cnt},
           "cpus": cpus}
    a = "/d/%s/audit.json" % kit
    if os.path.exists(a):
        A = json.load(open(a))
        out["first_run"] = {"fp": A.get("fp"), "records": A.get("records"), "raw_total": A.get("raw_total"), "user_seconds": A.get("user_seconds"),
                            "counters": {k: A.get("counters", {}).get(k) for k in ("live_rows", "systems", "lattices_E", "lattices_C", "empty", "points", "quadruples", "unique_records")}}
        out["same_records"] = (len(seen) == n and bad == 0 and A.get("fp") == fp)
    with open("/d/%s/total.json" % run, "w") as f:
        json.dump(out, f, indent=1)
    dat.commit()
    return out


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def ledger17(run):
    """One line per finished job of a test run: idx, record count, the three fingerprint values, user seconds, points, pruned."""
    import os, json
    from concurrent.futures import ThreadPoolExecutor
    dat.reload()
    d = "/d/%s/status" % run
    have = sorted(f for f in os.listdir(d) if f.endswith(".json"))
    def rd(f):
        r = json.load(open(os.path.join(d, f)))
        s = r.get("stderr", ""); pr = s.split("pruned_lattices")[1].split()[0] if "pruned_lattices" in s else "0"
        c = r["counters"]
        return "%d,%d,%d,%d,%d,%.2f,%s,%s,%s,%s,%s" % (r["i"], r["fp"]["n"], r["fp"]["s1"], r["fp"]["s2"], r["fp"]["x"], r["user_s"], c.get("points", ""), pr,
                                                 c.get("raw_pairs", ""), c.get("live_rows", ""), int(c.get("lattices_E", 0)) + int(c.get("lattices_C", 0)))
    with ThreadPoolExecutor(32) as ex:
        L = list(ex.map(rd, have))
    with open("/d/%s/ledger.csv" % run, "w") as f:
        f.write("idx,fp_n,fp_s1,fp_s2,fp_x,user_s,points,pruned,raw_pairs,live_rows,lattices\n" + "\n".join(L) + "\n")
    dat.commit()
    return {"run": run, "lines": len(L)}
