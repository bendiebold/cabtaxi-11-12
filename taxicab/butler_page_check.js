// butler_page_check.js : fingerprints of Bill Butler's lists, taken on his own pages.
// Open one of
//   https://www.durangobill.com/RamanujanPics/Rama5way.html   (five-way and higher)
//   https://www.durangobill.com/RamanujanPics/Rama6way.html   (six-way and higher)
// and paste this into the browser console.  It computes every sum I^3 + J^3 from the decompositions printed on
// the page, checks that all pairs of a line give the same sum, and prints two SHA-256 fingerprints.  Compare
// them with "page_check" in butler_lists_as_read.json; taxicab.py, Part 6, compares the same fingerprints with
// the values in that file and with our own list.
(async () => {
  const rows = document.body.innerText.split('\n').map(s => s.trim())
    .filter(s => /^\d+(\s+\d+){9,11}\s+\d\.\d{4}E\+\d{3}$/.test(s)).map(s => s.split(/\s+/));
  let unequal = 0; const sums = [], column = [];
  for (const r of rows) {
    const v = r.slice(0, -1).map(BigInt), s0 = v[0] ** 3n + v[1] ** 3n;
    for (let k = 2; k < v.length; k += 2) if (v[k] ** 3n + v[k + 1] ** 3n !== s0) unequal++;
    sums.push(s0); column.push(r[r.length - 1]);
  }
  const N12 = 1796086752557922708257372544n;   // the Cabtaxi(12) value
  const sha = async t => Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(t))))
    .map(b => b.toString(16).padStart(2, '0')).join('');
  const upTo = sums.filter(x => x <= N12).sort((a, b) => a < b ? -1 : a > b ? 1 : 0).map(String);
  console.log(JSON.stringify({
    lines: rows.length, lines_with_unequal_pairs: unequal, sums_up_to_cabtaxi12: upTo.length,
    sha256_column: await sha(column.join('\n')),
    sha256_exact_sums_up_to_cabtaxi12: await sha(upTo.join('\n'))
  }, null, 1));
})();
