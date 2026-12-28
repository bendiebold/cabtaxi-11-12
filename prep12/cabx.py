import modal

app = modal.App("cabx")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
src = modal.Volume.from_name("cab11")
VOLS = {"/s": src}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=8192, timeout=21600, max_containers=200, scaledown_window=5, restrict_modal_access=True)
def rows12(spec):
    """Window check at the Cabtaxi(12) size: run rs15 on the given rows (each pair written from its own row only)
    and keep the records whose n is in spec["want"].  The result goes to the volume; the return value is small."""
    import subprocess, os, hashlib, time, json
    srcp = "/s/c12/rs15.c"
    if hashlib.sha256(open(srcp, "rb").read()).hexdigest() != spec["sha"]:
        raise RuntimeError("rs15.c has the wrong checksum")
    if not os.path.exists("/tmp/rs15"):
        subprocess.run(["gcc", "-O3", "-march=native", "-o", "/tmp/rs15", srcp, "-lm"], check=True)
    with open("/tmp/rows.txt", "w") as f:
        for A, d in spec["rows"]:
            f.write("%d %d\n" % (A, d))
    t0 = time.time()
    env = dict(os.environ, RS_CANON="1", RS_PMAXBITS="25")
    p = subprocess.run(["/tmp/rs15", "rows", spec["N"], "/tmp/out.txt", spec["K"], "/tmp/rows.txt", "22"], capture_output=True, text=True, env=env)
    want = set(spec["want"])
    hits, nrec = [], 0
    if os.path.exists("/tmp/out.txt"):
        with open("/tmp/out.txt") as f:
            for ln in f:
                nrec += 1
                if ln.split(" ", 1)[0] in want:
                    hits.append(ln.strip())
    lines = p.stdout.strip().splitlines()
    res = {"tag": spec["tag"], "rows": spec["rows"], "rc": p.returncode, "err": p.stderr[-300:], "summary": lines[-1] if lines else "",
           "records": nrec, "hits": hits, "seconds": round(time.time() - t0, 1)}
    os.makedirs("/s/c12/win", exist_ok=True)
    with open("/s/c12/win/res_%s.json" % spec["tag"], "w") as f:
        json.dump(res, f)
    src.commit()
    return {"tag": spec["tag"], "rc": p.returncode, "records": nrec, "hits": len(hits), "seconds": res["seconds"]}
