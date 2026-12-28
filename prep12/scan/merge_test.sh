#!/bin/sh
# merge_test.sh N K A d k : run one row whole and in k parts; sort the parts; merge them; compare with the whole row.
N=$1; K=$2; A=$3; D=$4; KP=$5; BM=${BM:-norms.bin}
T=$(mktemp -d)
./rs18 job $N $T/whole.bin $K $BM $A $A $D $D 22 > $T/whole.txt 2>/dev/null || { echo "whole run failed"; exit 1; }
W=$(./fp $T/whole.bin)
./rsort $T/whole.bin $T/whole_sorted.bin > $T/ws.txt
p=0; while [ $p -lt $KP ]; do
  RS_PART=$p/$KP ./rs18 job $N $T/p$p.bin $K $BM $A $A $D $D 22 > $T/p$p.txt 2>/dev/null || { echo "part $p failed"; exit 1; }
  ./rsort $T/p$p.bin $T/s$p.bin > /dev/null || exit 1
  p=$((p+1)); done
M=$(./rmerge $T/out 1000000 $T/s*.bin) || { echo "merge failed"; exit 1; }
cat $T/out.*.bin > $T/merged.bin
if cmp -s $T/merged.bin $T/whole_sorted.bin; then SAME="merged file = sorted whole file, byte for byte"; else SAME="FILES DIFFER"; fi
echo "row A $A d $D parts $KP | whole: $W | $(cat $T/ws.txt) | merge: $M | $SAME"
rm -f $T/*.bin $T/*.txt; rmdir $T
