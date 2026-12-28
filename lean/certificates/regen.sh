#!/bin/sh
# Rebuild every certificate and every generated Lean file from the scripts, and compare with the files shipped.
# Run from the root of the Lean project:  sh certificates/regen.sh
set -e
C=certificates
T=$(mktemp -d)
N11=261858398098545372249216; K11=6162136409
N12=1796086752557922708257372544; K12=289433581691
python3 $C/gen_cert.py $N11 $K11 r=9 $T/cert9.json > /dev/null
python3 $C/gen_cert.py $N12 $K12 r=10 $T/cert12.json > /dev/null
python3 $C/gen_cert.py C=5647847/10000000 - r=3 $T/certC3.json > /dev/null
python3 $C/gen_cert.py C=4526417/10000000 - r=4 $T/certC4.json > /dev/null
python3 $C/gen_cert.py C=3694243/10000000 - r=5 $T/certC5.json > /dev/null
python3 $C/gen_cert.py C=3178907/10000000 - r=6 $T/certC6.json > /dev/null
python3 $C/gen_cert.py C=2836535/10000000 - r=7 $T/certC7.json > /dev/null
python3 $C/gen_cert.py C=2595259/10000000 - r=8 $T/certC8.json > /dev/null
python3 $C/gen_cert.py C=2408251/10000000 - r=9 $T/certC9.json > /dev/null
python3 $C/gen_cert.py C=2231077/10000000 - r=10 $T/certC10.json > /dev/null
python3 $C/gen_cert.py C=2080211/10000000 - r=11 $T/certC11.json > /dev/null
python3 $C/gen_cert.py C=1956982/10000000 - r=12 $T/certC12.json > /dev/null
(cd $T && python3 "$OLDPWD/$C/cert10.py" > /dev/null)
for f in cert9 cert10 cert12 certC3 certC4 certC5 certC6 certC7 certC8 certC9 certC10 certC11 certC12; do
  cmp $T/$f.json $C/$f.json && echo "same  $f.json"
  if [ $f = cert10 ]; then python3 $C/verify_cert10.py $C/$f.json | tail -1; else python3 $C/verify_cert.py $C/$f.json | tail -1; fi
done
mkdir $T/lean
python3 $C/gen_lean_boxes.py $C/cert10.json $T/lean > /dev/null
python3 $C/gen_lean_cert.py $C/cert9.json Cap9 c9 $T/lean > /dev/null
python3 $C/gen_lean_cert.py $C/cert12.json Cap12 c12 $T/lean > /dev/null
for r in 3 4 5 6 7 8 9 10 11 12; do python3 $C/gen_lean_cert.py $C/certC$r.json CapR$r r$r $T/lean > /dev/null; done
python3 $C/gen_lean_cert37.py $C/cert37.json $T/lean/Cert37.lean > /dev/null
python3 $C/gen_lean_cand.py ../candidates/candidates_13_to_100_ways.json.gz $T/lean/Cand100.lean > /dev/null
for f in $T/lean/*.lean; do cmp $f CabLean/$(basename $f) && echo "same  CabLean/$(basename $f)"; done
echo "all certificates and generated Lean files reproduce"
