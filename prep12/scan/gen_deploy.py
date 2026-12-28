#!/usr/bin/env python3
# gen_deploy.py RUN PLANFILE MAXC out.py [APP [SRCFOLDER]] : fill in the driver cab12.py for one deployment (app name, run folder, plan, checksums,
# container limit, and the folder of the volume that holds the sources, the plan and the shared table of norms).
import sys, hashlib
run, plan, maxc, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]; appname = sys.argv[5] if len(sys.argv) > 5 else "cab12s"; srcf = sys.argv[6] if len(sys.argv) > 6 else "src"
sha = lambda f: hashlib.sha256(open(f, "rb").read()).hexdigest()
s = open("cab12.py").read()
for old, new in (('modal.App("cab12")', 'modal.App("%s")' % appname), ('"RUNNAME"', '"%s"' % run), ('"PLANNAME"', '"%s"' % plan.split("/")[-1]), ('SRCDIR = V + "/src"', 'SRCDIR = V + "/%s"' % srcf),
                 ("RSORT_SHA", sha("rsort.c")), ("RMERGE_SHA", sha("rmerge.c")), ("PLAN_SHA", sha(plan)), ("max_containers=MAXC", "max_containers=%s" % maxc)):
    assert s.count(old) == 1, old
    s = s.replace(old, new)
open(out, "w").write(s); print(out, "sha256", hashlib.sha256(s.encode()).hexdigest())
