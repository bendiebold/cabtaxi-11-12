# launch_batch.py : run in the Modal sandbox.  Spawns one batch of the Cabtaxi(12) scan.
# Order of the runs: the parts of split rows first, then the whole jobs in the order of the plan.
# BATCH and SIZE are filled in before sending; APP is the deployed app.
import modal, struct, subprocess, time
APP, PLAN, BATCH, SIZE = "cab12s", "plan12_v3.bin", BATCHNO, BATCHSIZE
subprocess.run("cd /tmp && modal volume get cab12 /src3/%s plan.bin --force >/dev/null 2>&1" % PLAN, shell=True, check=True)
b = open("/tmp/plan.bin", "rb").read(); n = len(b) // 40
jobs = [struct.unpack_from("<5q", b, 40 * i) for i in range(n)]
specs = [[i, p] for i, j in enumerate(jobs) if j[4] > 1 for p in range(j[4])] + [[i, -1] for i, j in enumerate(jobs) if j[4] == 1]
lo, hi = BATCH * SIZE, min(len(specs), (BATCH + 1) * SIZE)
t0 = time.time()
if lo < hi:
    modal.Function.from_name(APP, "job").spawn_map(specs[lo:hi])
print("plan jobs", n, "runs", len(specs), "batch", BATCH, "spawned", max(0, hi - lo), "runs [%d, %d)" % (lo, hi), "in %.1f s" % (time.time() - t0), time.strftime("%H:%M:%S UTC", time.gmtime()))
