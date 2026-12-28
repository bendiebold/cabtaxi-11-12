import CabLean.Top

/-!
The 37 numbers up to N11 with ten or more ways, each with its ways (file certificate_m11_10plus.json).

`tenway_k`               : the k-th number has the listed ways (36 numbers with ten, and N11 with eleven).
`list37_hasWays`         : every number of the list has at least ten ways.
`ten_way_list_complete`  : under the scan and count assumptions, a positive n ≤ N11 has ten ways
                           exactly when it is in the list.
Generated from the certificate; every way is checked by the kernel (integer arithmetic).
-/
set_option linter.style.longLine false

namespace Cab

theorem tenway_1 : HasWays 933528127886302221000 10 := by
  refine hasWays_of_list 933528127886302221000 [(77480130, -77428260), (41337660, -41154750), (18421650, -17454840), (10852660, -7011550), (10060050, -4389840), (9877140, -3109470), (9781317, -1318317), (9773330, -84560), (8444345, 6920095), (8387730, 7002840)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_2 : HasWays 1812528168187500324288 10 := by
  refine hasWays_of_list 1812528168187500324288 [(40762267, -40395355), (13984698, -9734634), (13683189, -9083061), (12644892, -5937360), (12550566, -5478102), (12222392, -2371460), (12176892, 1911000), (12097904, 3472924), (11809980, 5488392), (11016642, 7805070)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_3 : HasWays 5169884720979808431000 10 := by
  refine hasWays_of_list 5169884720979808431000 [(137080230, -136988460), (73135860, -72812250), (32592150, -30881640), (19200860, -12405050), (17798550, -7766640), (17474940, -5501370), (17305407, -2332407), (16769430, 7686240), (14939995, 12243245), (14839830, 12389640)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_4 : HasWays 7468225023090417768000 10 := by
  refine hasWays_of_list 7468225023090417768000 [(154960260, -154856520), (82675320, -82309500), (36843300, -34909680), (21705320, -14023100), (20120100, -8779680), (19754280, -6218940), (19562634, -2636634), (19546660, -169120), (16888690, 13840190), (16775460, 14005680)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_5 : HasWays 7912938759446485425024 10 := by
  refine hasWays_of_list 7912938759446485425024 [(262432674, -262394370), (228303468, -228252852), (121652892, -121474404), (23274924, -16745460), (20136732, -6318564), (20018628, -4783212), (19930050, -1505826), (19720556, 6245452), (17969763, 12826653), (17282286, 14012082)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_6 : HasWays 8343989314217085215232 10 := by
  refine hasWays_of_list 8343989314217085215232 [(65055354, -64391418), (55303300, -54378532), (40936896, -39204984), (29005704, -25229568), (23669100, -17003532), (22808968, -15215200), (20730843, -8269275), (20411664, -5431608), (20281968, 941640), (17158596, 14876316)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_7 : HasWays 9698459188835013787008 10 := by
  refine hasWays_of_list 9698459188835013787008 [(280849002, -280808010), (244324764, -244270596), (28154151, -23280807), (24908252, -17920580), (21549836, -6761972), (21423444, -5118876), (21328650, -1611498), (20144502, 11507370), (19230799, 13726769), (18495078, 14995386)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_8 : HasWays 14500225345500002594304 10 := by
  refine hasWays_of_list 14500225345500002594304 [(81524534, -80790710), (27969396, -19469268), (27366378, -18166122), (25289784, -11874720), (25101132, -10956204), (24444784, -4742920), (24353784, 3822000), (24195808, 6945848), (23619960, 10976784), (22033284, 15610140)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_9 : HasWays 17734018105143600938496 10 := by
  refine hasWays_of_list 17734018105143600938496 [(83642598, -82788966), (52633152, -50406408), (37293048, -32438016), (30431700, -21861684), (30122768, -21252296), (29325816, -19562400), (26653941, -10631925), (26243568, -6983496), (26076816, 1210680), (22061052, 19126692)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_10 : HasWays 23315682946462073496000 10 := by
  refine hasWays_of_list 23315682946462073496000 [(226480380, -226328760), (120833160, -120298500), (53847900, -51021840), (31723160, -20495300), (30229395, -16271955), (29406300, -12831840), (28871640, -9089220), (28591542, -3853542), (24683470, 20227970), (24517980, 20469840)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_11 : HasWays 25205259452930159967000 10 := by
  refine hasWays_of_list 25205259452930159967000 [(232440390, -232284780), (124012980, -123464250), (55264950, -52364520), (32557980, -21034650), (30180150, -13169520), (29631420, -9328410), (29343951, -3954951), (29319990, -253680), (25333035, 20760285), (25163190, 21008520)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_12 : HasWays 33783350415956409051000 10 := by
  refine hasWays_of_list 33783350415956409051000 [(256280430, -256108860), (136732260, -136127250), (60933150, -57735240), (35897260, -23192050), (33275550, -14520240), (32670540, -10285170), (32353587, -4360587), (32199195, 7365645), (27931295, 22889545), (27744030, 23163240)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_13 : HasWays 34368619125626220629376 10 := by
  refine hasWays_of_list 34368619125626220629376 [(428179626, -428117130), (372495132, -372412548), (37974876, -27321540), (33228405, -13237749), (32854668, -10309236), (32661972, -7804188), (32517450, -2456874), (32175644, 10189948), (29319087, 20927697), (28197414, 22861818)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_14 : HasWays 41359077767838467448000 10 := by
  refine hasWays_of_list 41359077767838467448000 [(274160460, -273976920), (146271720, -145624500), (65184300, -61763280), (38401720, -24810100), (35597100, -15533280), (34949880, -11002740), (34610814, -4664814), (33538860, 15372480), (29879990, 24486490), (29679660, 24779280)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_15 : HasWays 48938260541062508755776 10 := by
  refine hasWays_of_list 48938260541062508755776 [(122286801, -121186065), (41954094, -29203902), (41049567, -27249183), (37934676, -17812080), (37651698, -16434306), (36667176, -7114380), (36530676, 5733000), (36293712, 10418772), (35429940, 16465176), (33049926, 23415210)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_16 : HasWays 59745800184723342144000 10 := by
  refine hasWays_of_list 59745800184723342144000 [(309920520, -309713040), (165350640, -164619000), (73686600, -69819360), (43410640, -28046200), (40240200, -17559360), (39508560, -12437880), (39125268, -5273268), (39093320, -338240), (33777380, 27680380), (33550920, 28011360)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_17 : HasWays 63303510075571883400192 10 := by
  refine hasWays_of_list 63303510075571883400192 [(524865348, -524788740), (456606936, -456505704), (243305784, -242948808), (46549848, -33490920), (40273464, -12637128), (40037256, -9566424), (39860100, -3011652), (39441112, 12490904), (35939526, 25653306), (34564572, 28024164)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_18 : HasWays 66751914513736681721856 10 := by
  refine hasWays_of_list 66751914513736681721856 [(130110708, -128782836), (110606600, -108757064), (81873792, -78409968), (58011408, -50459136), (47338200, -34007064), (45617936, -30430400), (41461686, -16538550), (40823328, -10863216), (40563936, 1883280), (34317192, 29752632)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_19 : HasWays 77587673510680110296064 10 := by
  refine hasWays_of_list 77587673510680110296064 [(561698004, -561616020), (488649528, -488541192), (56308302, -46561614), (49816504, -35841160), (43099672, -13523944), (42846888, -10237752), (42657300, -3222996), (40289004, 23014740), (38461598, 27453538), (36990156, 29990772)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_20 : HasWays 81466356445928819269632 10 := by
  refine hasWays_of_list 81466356445928819269632 [(570906168, -570822840), (496660176, -496550064), (53718117, -41897061), (50633168, -36428720), (44304540, -17650332), (43806224, -13745648), (43549296, -10405584), (43356600, -3275832), (39092116, 27903596), (37596552, 30482424)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_21 : HasWays 90865893855941112983256 10 := by
  refine hasWays_of_list 90865893855941112983256 [(356408598, -356169996), (190153236, -189311850), (84739590, -80292264), (49922236, -32253130), (46276230, -20193264), (45434844, -14303562), (44957318, -388976), (43600518, 19984224), (38843987, 31832437), (38583558, 32213064)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_22 : HasWays 99539733000590974485576 10 := by
  refine hasWays_of_list 99539733000590974485576 [(240810492, -240236958), (65385026, -56461580), (49012002, -26302068), (46517744, -10385102), (46431099, -8235747), (46345026, -1435980), (46204704, 9649458), (45699927, 16000257), (44019313, 24240359), (40717560, 31759026)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_23 : HasWays 116001802764000020754432 10 := by
  refine hasWays_of_list 116001802764000020754432 [(163049068, -161581420), (55938792, -38938536), (54732756, -36332244), (50579568, -23749440), (50202264, -21912408), (48889568, -9485840), (48707568, 7644000), (48391616, 13891696), (47239920, 21953568), (44066568, 31220280)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_24 : HasWays 116691015985787777625000 10 := by
  refine hasWays_of_list 116691015985787777625000 [(387400650, -387141300), (206688300, -205773750), (92108250, -87274200), (54263300, -35057750), (50300250, -21949200), (49385700, -15547350), (48906585, -6591585), (48866650, -422800), (42221725, 34600475), (41938650, 35014200)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_25 : HasWays 139586887466454827637000 10 := by
  refine hasWays_of_list 139586887466454827637000 [(411240690, -410965380), (219407580, -218436750), (97776450, -92644920), (57602580, -37215150), (53395650, -23299920), (52424820, -16504110), (51916221, -6997221), (50308290, 23058720), (44819985, 36729735), (44519490, 37168920)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_26 : HasWays 141872144841148807507968 10 := by
  refine hasWays_of_list 141872144841148807507968 [(167285196, -165577932), (105266304, -100812816), (74586096, -64876032), (60863400, -43723368), (60245536, -42504592), (58651632, -39124800), (53307882, -21263850), (52487136, -13966992), (52153632, 2421360), (44122104, 38253384)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_27 : HasWays 172183888072188862632000 10 := by
  refine hasWays_of_list 172183888072188862632000 [(441040740, -440745480), (235306680, -234265500), (104861700, -99358320), (76961493, -65705493), (61776680, -39911900), (57264900, -24988320), (56223720, -17700060), (55678266, -7504266), (48067810, 39391310), (47745540, 39862320)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_28 : HasWays 182142540088152198943752 10 := by
  refine hasWays_of_list 182142540088152198943752 [(449384754, -449083908), (239758428, -238697550), (106845570, -101238072), (62945428, -40666990), (58348290, -25461072), (57287412, -18034926), (56685314, -490448), (56499492, 12131154), (48977201, 40136551), (48648834, 40616472)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_29 : HasWays 182427643564998714792000 10 := by
  refine hasWays_of_list 182427643564998714792000 [(121986984, -117755484), (110778500, -105583520), (96458980, -89422600), (63891975, -42797895), (56733348, -5629848), (56692335, 6011985), (56226715, 16715045), (53157560, 31820260), (52171140, 34320720), (51452870, 35885290)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_30 : HasWays 184681024752434446926144 10 := by
  refine hasWays_of_list 184681024752434446926144 [(182655417, -180791289), (155274650, -152678186), (114938208, -110075532), (81439092, -70836864), (66455550, -47740686), (64040564, -42719600), (58821986, -26611058), (57309672, -15250284), (50551248, 38144628), (48176058, 41768118)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_31 : HasWays 186525463571696587968000 10 := by
  refine hasWays_of_list 186525463571696587968000 [(452960760, -452657520), (241666320, -240597000), (107695800, -102043680), (63446320, -40990600), (60458790, -32543910), (58812600, -25663680), (57743280, -18178440), (57183084, -7707084), (49366940, 40455940), (49035960, 40939680)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_32 : HasWays 187259652318328179839424 10 := by
  refine hasWays_of_list 187259652318328179839424 [(191269099, -189547435), (65620506, -45677898), (64205733, -42620517), (59333724, -27859920), (57351224, -11127620), (57210762, 1680966), (57137724, 8967000), (56767088, 16296028), (55416060, 25753224), (51693474, 36623790)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_33 : HasWays 201642075623441279736000 10 := by
  refine hasWays_of_list 201642075623441279736000 [(464880780, -464569560), (248025960, -246928500), (110529900, -104729040), (65115960, -42069300), (60360300, -26339040), (59262840, -18656820), (58687902, -7909902), (58639980, -507360), (50666070, 41520570), (50326380, 42017040)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_34 : HasWays 213649346505055106475648 10 := by
  refine hasWays_of_list 213649346505055106475648 [(787298022, -787183110), (684910404, -684758556), (364958676, -364423212), (69824772, -50236380), (60410196, -18955692), (60055884, -14349636), (59790150, -4517478), (59161668, 18736356), (53909289, 38479959), (51846858, 42036246)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_35 : HasWays 225287711483861300811264 10 := by
  refine hasWays_of_list 225287711483861300811264 [(195166062, -193174254), (165909900, -163135596), (122810688, -117614952), (87017112, -75688704), (71007300, -51010596), (68426904, -45645600), (62192529, -24807825), (61234992, -16294824), (60845904, 2824920), (51475788, 44628948)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_36 : HasWays 226566021023437540536000 10 := by
  refine hasWays_of_list 226566021023437540536000 [(203811335, -201976775), (69923490, -48673170), (68415945, -45415305), (63224460, -29686800), (62752830, -27390510), (61111960, -11857300), (60884460, 9555000), (60489520, 17364620), (59049900, 27441960), (55083210, 39025350)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

theorem tenway_37 : HasWays 261858398098545372249216 11 := by
  refine hasWays_of_list 261858398098545372249216 [(842547006, -842424030), (732974292, -732811788), (84462453, -69842421), (74724756, -53761740), (64649508, -20285916), (64270332, -15356628), (63985950, -4834494), (63313364, 20051188), (60433506, 34522110), (57692397, 41180307), (55485234, 44986158)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [IsWayC] <;> norm_num

/-- The numbers up to N11 with ten or more ways, in increasing order. -/
def list37 : List ℤ :=
  [933528127886302221000,
   1812528168187500324288,
   5169884720979808431000,
   7468225023090417768000,
   7912938759446485425024,
   8343989314217085215232,
   9698459188835013787008,
   14500225345500002594304,
   17734018105143600938496,
   23315682946462073496000,
   25205259452930159967000,
   33783350415956409051000,
   34368619125626220629376,
   41359077767838467448000,
   48938260541062508755776,
   59745800184723342144000,
   63303510075571883400192,
   66751914513736681721856,
   77587673510680110296064,
   81466356445928819269632,
   90865893855941112983256,
   99539733000590974485576,
   116001802764000020754432,
   116691015985787777625000,
   139586887466454827637000,
   141872144841148807507968,
   172183888072188862632000,
   182142540088152198943752,
   182427643564998714792000,
   184681024752434446926144,
   186525463571696587968000,
   187259652318328179839424,
   201642075623441279736000,
   213649346505055106475648,
   225287711483861300811264,
   226566021023437540536000,
   261858398098545372249216]

theorem list37_length : list37.length = 37 := by rfl

theorem hasWays_mono {n : ℤ} {r s : ℕ} (h : HasWays n r) (hs : s ≤ r) : HasWays n s := by
  obtain ⟨W, hW, hc⟩ := h
  exact ⟨W, hW, le_trans hs hc⟩

theorem list37_hasWays : ∀ n ∈ list37, HasWays n 10 := by
  intro n hn
  simp only [list37, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact hasWays_mono tenway_1 (by norm_num)
  · exact hasWays_mono tenway_2 (by norm_num)
  · exact hasWays_mono tenway_3 (by norm_num)
  · exact hasWays_mono tenway_4 (by norm_num)
  · exact hasWays_mono tenway_5 (by norm_num)
  · exact hasWays_mono tenway_6 (by norm_num)
  · exact hasWays_mono tenway_7 (by norm_num)
  · exact hasWays_mono tenway_8 (by norm_num)
  · exact hasWays_mono tenway_9 (by norm_num)
  · exact hasWays_mono tenway_10 (by norm_num)
  · exact hasWays_mono tenway_11 (by norm_num)
  · exact hasWays_mono tenway_12 (by norm_num)
  · exact hasWays_mono tenway_13 (by norm_num)
  · exact hasWays_mono tenway_14 (by norm_num)
  · exact hasWays_mono tenway_15 (by norm_num)
  · exact hasWays_mono tenway_16 (by norm_num)
  · exact hasWays_mono tenway_17 (by norm_num)
  · exact hasWays_mono tenway_18 (by norm_num)
  · exact hasWays_mono tenway_19 (by norm_num)
  · exact hasWays_mono tenway_20 (by norm_num)
  · exact hasWays_mono tenway_21 (by norm_num)
  · exact hasWays_mono tenway_22 (by norm_num)
  · exact hasWays_mono tenway_23 (by norm_num)
  · exact hasWays_mono tenway_24 (by norm_num)
  · exact hasWays_mono tenway_25 (by norm_num)
  · exact hasWays_mono tenway_26 (by norm_num)
  · exact hasWays_mono tenway_27 (by norm_num)
  · exact hasWays_mono tenway_28 (by norm_num)
  · exact hasWays_mono tenway_29 (by norm_num)
  · exact hasWays_mono tenway_30 (by norm_num)
  · exact hasWays_mono tenway_31 (by norm_num)
  · exact hasWays_mono tenway_32 (by norm_num)
  · exact hasWays_mono tenway_33 (by norm_num)
  · exact hasWays_mono tenway_34 (by norm_num)
  · exact hasWays_mono tenway_35 (by norm_num)
  · exact hasWays_mono tenway_36 (by norm_num)
  · exact hasWays_mono tenway_37 (by norm_num)

theorem list37_le : ∀ n ∈ list37, 0 < n ∧ n ≤ N11 := by
  intro n hn
  simp only [list37, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [N11] <;> norm_num

/-- **The complete list of ten-way numbers up to N11**, given the scan and the count. -/
theorem ten_way_list_complete (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hscan : ScanComplete N11 6162136409 Rec)
    (hcount : ∀ n, 0 < n → n ≤ N11 → CoverTwo Rec n → HasWays n 10 → n ∈ list37) :
    ∀ n, 0 < n → n ≤ N11 → (HasWays n 10 ↔ n ∈ list37) := by
  intro n hn0 hn
  constructor
  · exact ten_ways_of_scan Rec hscan {m | m ∈ list37} hcount n hn0 hn
  · exact list37_hasWays n

end Cab
