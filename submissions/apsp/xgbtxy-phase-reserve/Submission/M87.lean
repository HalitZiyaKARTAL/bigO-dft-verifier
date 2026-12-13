import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

theorem clip_root1111 : checkedClip polygon_root111 [-667393588, -10000000000, 6782024577] (1) = .ok polygon_root1111 := by decide +kernel
theorem clip_root111 : checkedClip polygon_root11 [-438242227, 10000000000, -828263708] (1) = .ok polygon_root111 := by decide +kernel
theorem clip_root1011000000001 : checkedClip polygon_root101100000000 [-1422225475, -10000000000, 6486521219] (1) = .ok polygon_root1011000000001 := by decide +kernel
theorem clip_root10110000001 : checkedClip polygon_root1011000000 [-661557901, -10000000000, 4309041617] (1) = .ok polygon_root10110000001 := by decide +kernel
theorem clip_root1011000001 : checkedClip polygon_root101100000 [-1661533624, -10000000000, 7169263837] (1) = .ok polygon_root1011000001 := by decide +kernel
theorem clip_root101101 : checkedClip polygon_root10110 [-3173090651, -5890482088, 10000000000] (1) = .ok polygon_root101101 := by decide +kernel
theorem clip_root101001 : checkedClip polygon_root10100 [1580457, -10000000000, 5060508159] (1) = .ok polygon_root101001 := by decide +kernel
theorem clip_root10101 : checkedClip polygon_root1010 [-622619595, -10000000000, 6711238050] (1) = .ok polygon_root10101 := by decide +kernel
theorem clip_root100111101 : checkedClip polygon_root10011110 [1498971039, -10000000000, -7951099] (1) = .ok polygon_root100111101 := by decide +kernel
theorem clip_root10011111 : checkedClip polygon_root1001111 [7021407580, -3697345810, -10000000000] (1) = .ok polygon_root10011111 := by decide +kernel
theorem clip_root1001110110001000000001 : checkedClip polygon_root100111011000100000000 [1436855060, -10000000000, 33471582] (1) = .ok polygon_root1001110110001000000001 := by decide +kernel
theorem clip_root10011101100010000001 : checkedClip polygon_root1001110110001000000 [1442170830, -10000000000, 24623123] (1) = .ok polygon_root10011101100010000001 := by decide +kernel
theorem clip_root100111011000100001 : checkedClip polygon_root10011101100010000 [1440617255, -10000000000, 26517656] (1) = .ok polygon_root100111011000100001 := by decide +kernel
theorem clip_root1001110110001001 : checkedClip polygon_root100111011000100 [1440885278, -10000000000, 25228798] (1) = .ok polygon_root1001110110001001 := by decide +kernel
theorem clip_root1001110110000101 : checkedClip polygon_root100111011000010 [1513642969, -10000000000, -96846951] (1) = .ok polygon_root1001110110000101 := by decide +kernel
theorem clip_root100111011000001 : checkedClip polygon_root10011101100000 [-4251666831, 10000000000, 4440996872] (1) = .ok polygon_root100111011000001 := by decide +kernel
theorem clip_root100111011001 : checkedClip polygon_root10011101100 [-1518018501, 10000000000, 50213962] (1) = .ok polygon_root100111011001 := by decide +kernel
theorem clip_root10011101101 : checkedClip polygon_root1001110110 [6922128335, -5495972773, -10000000000] (1) = .ok polygon_root10011101101 := by decide +kernel
theorem clip_root1001110111 : checkedClip polygon_root100111011 [-6966481290, 3913675464, 10000000000] (1) = .ok polygon_root1001110111 := by decide +kernel
theorem clip_root1001110101000001 : checkedClip polygon_root100111010100000 [-1362494216, 10000000000, -191047638] (1) = .ok polygon_root1001110101000001 := by decide +kernel
theorem clip_root10011101010001 : checkedClip polygon_root1001110101000 [513536963, 10000000000, -3021218558] (1) = .ok polygon_root10011101010001 := by decide +kernel
theorem clip_root100111010101 : checkedClip polygon_root10011101010 [2136462534, 10000000000, -5536289394] (1) = .ok polygon_root100111010101 := by decide +kernel
theorem clip_root10011101000101 : checkedClip polygon_root1001110100010 [-1379628426, 10000000000, -128224217] (1) = .ok polygon_root10011101000101 := by decide +kernel
theorem clip_root1001110100011 : checkedClip polygon_root100111010001 [-1423015975, 10000000000, -60497597] (1) = .ok polygon_root1001110100011 := by decide +kernel
theorem clip_root100111010000010101 : checkedClip polygon_root10011101000001010 [-867533266, 10000000000, -894998763] (1) = .ok polygon_root100111010000010101 := by decide +kernel
theorem clip_root10011101000001011 : checkedClip polygon_root1001110100000101 [-2190954804, 10000000000, 1208406024] (1) = .ok polygon_root10011101000001011 := by decide +kernel
theorem clip_root10011101000001001 : checkedClip polygon_root1001110100000100 [-7440438800, 10000000000, 9683000419] (1) = .ok polygon_root10011101000001001 := by decide +kernel
theorem clip_root1001110100000010001 : checkedClip polygon_root100111010000001000 [-1376951685, 10000000000, -87360083] (1) = .ok polygon_root1001110100000010001 := by decide +kernel
theorem clip_root1001110100000011 : checkedClip polygon_root100111010000001 [-3865836672, 10000000000, 3831086948] (1) = .ok polygon_root1001110100000011 := by decide +kernel
theorem clip_root10011101000000011 : checkedClip polygon_root1001110100000001 [5213815235, 8476116477, -10000000000] (1) = .ok polygon_root10011101000000011 := by decide +kernel
theorem clip_root100111010000001 : checkedClip polygon_root10011101000000 [5683152934, 4784379660, -10000000000] (1) = .ok polygon_root100111010000001 := by decide +kernel
theorem clip_root10011101000001 : checkedClip polygon_root1001110100000 [6133180646, 1502877429, -10000000000] (1) = .ok polygon_root10011101000001 := by decide +kernel
theorem clip_root100111010001 : checkedClip polygon_root10011101000 [-4482678471, 10000000000, 4729676007] (1) = .ok polygon_root100111010001 := by decide +kernel
theorem clip_root10011101001 : checkedClip polygon_root1001110100 [-1430141111, 10000000000, -64706319] (1) = .ok polygon_root10011101001 := by decide +kernel
theorem clip_root1001110001 : checkedClip polygon_root100111000 [-1025603311, 10000000000, -513235642] (1) = .ok polygon_root1001110001 := by decide +kernel
theorem clip_root10011101 : checkedClip polygon_root1001110 [-1050472369, 10000000000, -514533882] (1) = .ok polygon_root10011101 := by decide +kernel
theorem clip_root100111 : checkedClip polygon_root10011 [-551867856, 10000000000, -913020253] (1) = .ok polygon_root100111 := by decide +kernel
theorem clip_root10010101 : checkedClip polygon_root1001010 [-1438180950, 10000000000, 902107140] (1) = .ok polygon_root10010101 := by decide +kernel
theorem clip_root1001011 : checkedClip polygon_root100101 [-5722465633, 4664407411, 10000000000] (1) = .ok polygon_root1001011 := by decide +kernel
theorem clip_root10010011101 : checkedClip polygon_root1001001110 [2213265605, -10000000000, -1344003273] (1) = .ok polygon_root10010011101 := by decide +kernel
theorem clip_root100100110011000000011 : checkedClip polygon_root10010011001100000001 [6673844316, -10000000000, -8318672861] (1) = .ok polygon_root100100110011000000011 := by decide +kernel
theorem clip_root100100110011000001 : checkedClip polygon_root10010011001100000 [-1536518119, 10000000000, 103122656] (1) = .ok polygon_root100100110011000001 := by decide +kernel
theorem clip_root10010011001100001 : checkedClip polygon_root1001001100110000 [-1562928307, 10000000000, 144447902] (1) = .ok polygon_root10010011001100001 := by decide +kernel
theorem clip_root100100110011001 : checkedClip polygon_root10010011001100 [-1562918874, 10000000000, 143452093] (1) = .ok polygon_root100100110011001 := by decide +kernel
theorem clip_root1001001100111 : checkedClip polygon_root100100110011 [-1711298677, 10000000000, 376823117] (1) = .ok polygon_root1001001100111 := by decide +kernel
theorem clip_root10010011000011 : checkedClip polygon_root1001001100001 [1448318628, -10000000000, 63621089] (1) = .ok polygon_root10010011000011 := by decide +kernel
theorem clip_root10010011001 : checkedClip polygon_root1001001100 [1702540091, -10000000000, -361650378] (1) = .ok polygon_root10010011001 := by decide +kernel
theorem clip_root100100111 : checkedClip polygon_root10010011 [6870580669, -6579301304, -10000000000] (1) = .ok polygon_root100100111 := by decide +kernel
theorem clip_root1001001011 : checkedClip polygon_root100100101 [-6448519024, 6053371644, 10000000000] (1) = .ok polygon_root1001001011 := by decide +kernel
theorem clip_root100100100011 : checkedClip polygon_root10010010001 [4808526630, -10000000000, -6046055001] (1) = .ok polygon_root100100100011 := by decide +kernel
theorem clip_root10010010000001 : checkedClip polygon_root1001001000000 [-2928499915, -10000000000, 8010872207] (1) = .ok polygon_root10010010000001 := by decide +kernel
theorem clip_root100100100001 : checkedClip polygon_root10010010000 [790633686, -10000000000, 1154095315] (1) = .ok polygon_root100100100001 := by decide +kernel
theorem clip_root100100101 : checkedClip polygon_root10010010 [312991640, -10000000000, 2018603690] (1) = .ok polygon_root100100101 := by decide +kernel
theorem clip_root10010011 : checkedClip polygon_root1001001 [-5286920055, -2859894320, 10000000000] (1) = .ok polygon_root10010011 := by decide +kernel
theorem clip_root100100000000011 : checkedClip polygon_root10010000000001 [2121595883, -10000000000, -14839854] (1) = .ok polygon_root100100000000011 := by decide +kernel
theorem clip_root10010000000001 : checkedClip polygon_root1001000000000 [-2692955662, -10000000000, 8283956875] (1) = .ok polygon_root10010000000001 := by decide +kernel
theorem clip_root10010000001 : checkedClip polygon_root1001000000 [295006946, -10000000000, 2559771232] (1) = .ok polygon_root10010000001 := by decide +kernel
theorem clip_root100100001 : checkedClip polygon_root10010000 [1331268317, -10000000000, 672330230] (1) = .ok polygon_root100100001 := by decide +kernel
theorem clip_root10010001 : checkedClip polygon_root1001000 [445284094, -10000000000, 2265703768] (1) = .ok polygon_root10010001 := by decide +kernel
theorem clip_root100101 : checkedClip polygon_root10010 [1147665088, -10000000000, 365256017] (1) = .ok polygon_root100101 := by decide +kernel
theorem clip_root10001101 : checkedClip polygon_root1000110 [2380164090, -10000000000, -220542739] (1) = .ok polygon_root10001101 := by decide +kernel
theorem clip_root1000100101001 : checkedClip polygon_root100010010100 [-2051182801, 10000000000, 960742923] (1) = .ok polygon_root1000100101001 := by decide +kernel
theorem clip_root100010010101 : checkedClip polygon_root10001001010 [-1005584673, 10000000000, -646633671] (1) = .ok polygon_root100010010101 := by decide +kernel
theorem clip_root10001001011 : checkedClip polygon_root1000100101 [609189051, 10000000000, -3063181075] (1) = .ok polygon_root10001001011 := by decide +kernel
theorem clip_root100010010001 : checkedClip polygon_root10001001000 [2049675690, -10000000000, -812311718] (1) = .ok polygon_root100010010001 := by decide +kernel
theorem clip_root1000100101 : checkedClip polygon_root100010010 [3909768852, -10000000000, -3680753917] (1) = .ok polygon_root1000100101 := by decide +kernel
theorem clip_root100010011 : checkedClip polygon_root10001001 [4950163196, -10000000000, -5468336326] (1) = .ok polygon_root100010011 := by decide +kernel
theorem clip_root1000100001000000000011 : checkedClip polygon_root100010000100000000001 [6644009415, 4299796451, -10000000000] (1) = .ok polygon_root1000100001000000000011 := by decide +kernel
theorem clip_root100010000100000000001 : checkedClip polygon_root10001000010000000000 [2363492385, -10000000000, -1198641424] (1) = .ok polygon_root100010000100000000001 := by decide +kernel
theorem clip_root100010000100000001 : checkedClip polygon_root10001000010000000 [-1290075271, 10000000000, -288310456] (1) = .ok polygon_root100010000100000001 := by decide +kernel
theorem clip_root1000100001000001 : checkedClip polygon_root100010000100000 [-1164945557, 10000000000, -463947106] (1) = .ok polygon_root1000100001000001 := by decide +kernel
theorem clip_root10001000010001 : checkedClip polygon_root1000100001000 [-837077895, 10000000000, -920088695] (1) = .ok polygon_root10001000010001 := by decide +kernel
theorem clip_root100010000101 : checkedClip polygon_root10001000010 [6768373019, 2558045904, -10000000000] (1) = .ok polygon_root100010000101 := by decide +kernel
theorem clip_root10001000011 : checkedClip polygon_root1000100001 [-754898616, 10000000000, -1107291015] (1) = .ok polygon_root10001000011 := by decide +kernel
theorem clip_root10001000000101 : checkedClip polygon_root1000100000010 [-519319937, 10000000000, -1066638641] (1) = .ok polygon_root10001000000101 := by decide +kernel
theorem clip_root10001000000000001001 : checkedClip polygon_root1000100000000000100 [-383929543, 10000000000, -1240396476] (1) = .ok polygon_root10001000000000001001 := by decide +kernel
theorem clip_root100010000000000011 : checkedClip polygon_root10001000000000001 [-658138323, 10000000000, -859922159] (1) = .ok polygon_root100010000000000011 := by decide +kernel
theorem clip_root100010000000000001 : checkedClip polygon_root10001000000000000 [-1018770349, 10000000000, -505996530] (1) = .ok polygon_root100010000000000001 := by decide +kernel
theorem clip_root1000100000000001 : checkedClip polygon_root100010000000000 [5903878723, 6912439109, -10000000000] (1) = .ok polygon_root1000100000000001 := by decide +kernel
theorem clip_root10001000000001 : checkedClip polygon_root1000100000000 [-996835490, 10000000000, -539626235] (1) = .ok polygon_root10001000000001 := by decide +kernel
theorem clip_root1000100001 : checkedClip polygon_root100010000 [-581294711, 10000000000, -1183257493] (1) = .ok polygon_root1000100001 := by decide +kernel
theorem clip_root10001001 : checkedClip polygon_root1000100 [3401755491, 10000000000, -7029874820] (1) = .ok polygon_root10001001 := by decide +kernel
theorem clip_root100001111 : checkedClip polygon_root10000111 [2295401870, -10000000000, -903365512] (1) = .ok polygon_root100001111 := by decide +kernel
theorem clip_root100001101 : checkedClip polygon_root10000110 [2316907132, -10000000000, -453849907] (1) = .ok polygon_root100001101 := by decide +kernel
theorem clip_root100000111 : checkedClip polygon_root10000011 [1412144862, 10000000000, -3972479275] (1) = .ok polygon_root100000111 := by decide +kernel
theorem clip_root100000011 : checkedClip polygon_root10000001 [2438780651, -10000000000, -242307118] (1) = .ok polygon_root100000011 := by decide +kernel
theorem clip_root1000000001111 : checkedClip polygon_root100000000111 [2320094483, -10000000000, -512419965] (1) = .ok polygon_root1000000001111 := by decide +kernel
theorem clip_root1000000001011 : checkedClip polygon_root100000000101 [-384477852, 10000000000, -748670831] (1) = .ok polygon_root1000000001011 := by decide +kernel
theorem clip_root10000000011 : checkedClip polygon_root1000000001 [-803579358, 10000000000, -556287406] (1) = .ok polygon_root10000000011 := by decide +kernel
theorem clip_root10000000000111 : checkedClip polygon_root1000000000011 [2050380899, -10000000000, -231779003] (1) = .ok polygon_root10000000000111 := by decide +kernel
theorem clip_root10000000000101 : checkedClip polygon_root1000000000010 [-2318245122, 10000000000, -374098684] (1) = .ok polygon_root10000000000101 := by decide +kernel
theorem clip_root10000000000011 : checkedClip polygon_root1000000000001 [10000000000, -9154661724, -8431679171] (1) = .ok polygon_root10000000000011 := by decide +kernel
theorem clip_root10000000000001 : checkedClip polygon_root1000000000000 [-656434992, -10000000000, 1649904733] (1) = .ok polygon_root10000000000001 := by decide +kernel
theorem clip_root100000000001 : checkedClip polygon_root10000000000 [615049274, 10000000000, -2695162721] (1) = .ok polygon_root100000000001 := by decide +kernel
theorem clip_root100000001 : checkedClip polygon_root10000000 [4117449728, -10000000000, -2885125777] (1) = .ok polygon_root100000001 := by decide +kernel
theorem clip_root10000001 : checkedClip polygon_root1000000 [-196801879, 10000000000, -2178521171] (1) = .ok polygon_root10000001 := by decide +kernel
theorem clip_root100001 : checkedClip polygon_root10000 [4764445502, 10000000000, -7814842045] (1) = .ok polygon_root100001 := by decide +kernel
theorem clip_root10001 : checkedClip polygon_root1000 [8699008128, -3892720145, -10000000000] (1) = .ok polygon_root10001 := by decide +kernel
theorem clip_root101 : checkedClip polygon_root10 [3756514263, 1359404443, -10000000000] (1) = .ok polygon_root101 := by decide +kernel
theorem clip_root01 : checkedClip polygon_root0 [-7492294523, -10000000000, 839114401] (1) = .ok polygon_root01 := by decide +kernel

end
