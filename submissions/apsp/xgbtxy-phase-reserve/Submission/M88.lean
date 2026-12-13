import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

theorem clip_root11100 : checkedClip polygon_root1110 [-466967167, -10000000000, 5740373335] (-1) = .ok polygon_root11100 := by decide +kernel
theorem clip_root101100000000 : checkedClip polygon_root10110000000 [-976952451, -10000000000, 5213688835] (-1) = .ok polygon_root101100000000 := by decide +kernel
theorem clip_root101100000 : checkedClip polygon_root10110000 [-1743649847, -10000000000, 7384430851] (-1) = .ok polygon_root101100000 := by decide +kernel
theorem clip_root10110000 : checkedClip polygon_root1011000 [-566679984, -10000000000, 4033808457] (-1) = .ok polygon_root10110000 := by decide +kernel
theorem clip_root1011000 : checkedClip polygon_root101100 [-2265770023, -10000000000, 8787569333] (-1) = .ok polygon_root1011000 := by decide +kernel
theorem clip_root10110 : checkedClip polygon_root1011 [-800800018, -10000000000, 4640034379] (-1) = .ok polygon_root10110 := by decide +kernel
theorem clip_root1010 : checkedClip polygon_root101 [399815331, -10000000000, 4007087153] (-1) = .ok polygon_root1010 := by decide +kernel
theorem clip_root10011101110 : checkedClip polygon_root1001110111 [7852432070, -9805258268, -10000000000] (-1) = .ok polygon_root10011101110 := by decide +kernel
theorem clip_root10011101100010000000000 : checkedClip polygon_root1001110110001000000000 [-1173226097, -10000000000, 4142560849] (-1) = .ok polygon_root10011101100010000000000 := by decide +kernel
theorem clip_root100111011000100000000 : checkedClip polygon_root10011101100010000000 [1444503678, -10000000000, 21178659] (-1) = .ok polygon_root100111011000100000000 := by decide +kernel
theorem clip_root1001110110001000000 : checkedClip polygon_root100111011000100000 [1442547549, -10000000000, 23725983] (-1) = .ok polygon_root1001110110001000000 := by decide +kernel
theorem clip_root10011101100010000 : checkedClip polygon_root1001110110001000 [1420055937, -10000000000, 58466168] (-1) = .ok polygon_root10011101100010000 := by decide +kernel
theorem clip_root100111011000100 : checkedClip polygon_root10011101100010 [1431444765, -10000000000, 39711469] (-1) = .ok polygon_root100111011000100 := by decide +kernel
theorem clip_root10011101100010 : checkedClip polygon_root1001110110001 [4285993778, -10000000000, -4443705579] (-1) = .ok polygon_root10011101100010 := by decide +kernel
theorem clip_root100111011000010 : checkedClip polygon_root10011101100001 [-5366953140, -6670164710, 10000000000] (-1) = .ok polygon_root100111011000010 := by decide +kernel
theorem clip_root10011101100000 : checkedClip polygon_root1001110110000 [-6660190874, 10000000000, 8241310423] (-1) = .ok polygon_root10011101100000 := by decide +kernel
theorem clip_root1001110110000 : checkedClip polygon_root100111011000 [-7423417579, 7412632438, 10000000000] (-1) = .ok polygon_root1001110110000 := by decide +kernel
theorem clip_root10011101010110 : checkedClip polygon_root1001110101011 [4661679090, 10000000000, -9502612871] (-1) = .ok polygon_root10011101010110 := by decide +kernel
theorem clip_root1001110101010 : checkedClip polygon_root100111010101 [3800551447, -10000000000, -3619476091] (-1) = .ok polygon_root1001110101010 := by decide +kernel
theorem clip_root10011101010000000 : checkedClip polygon_root1001110101000000 [-7695951445, 7595278167, 10000000000] (-1) = .ok polygon_root10011101010000000 := by decide +kernel
theorem clip_root100111010100000 : checkedClip polygon_root10011101010000 [-1399508463, 10000000000, -135467310] (-1) = .ok polygon_root100111010100000 := by decide +kernel
theorem clip_root1001110101000 : checkedClip polygon_root100111010100 [-1412241949, 10000000000, -116576318] (-1) = .ok polygon_root1001110101000 := by decide +kernel
theorem clip_root10011101010 : checkedClip polygon_root1001110101 [-1412763976, 10000000000, -117435757] (-1) = .ok polygon_root10011101010 := by decide +kernel
theorem clip_root100111010000010010 : checkedClip polygon_root10011101000001001 [-880496846, 10000000000, -848941400] (-1) = .ok polygon_root100111010000010010 := by decide +kernel
theorem clip_root1001110100000100 : checkedClip polygon_root100111010000010 [-7270162080, 7141823497, 10000000000] (-1) = .ok polygon_root1001110100000100 := by decide +kernel
theorem clip_root100111010000010 : checkedClip polygon_root10011101000001 [-1418644253, 10000000000, -34728176] (-1) = .ok polygon_root100111010000010 := by decide +kernel
theorem clip_root100111010000001000 : checkedClip polygon_root10011101000000100 [-1257065170, 10000000000, -276417136] (-1) = .ok polygon_root100111010000001000 := by decide +kernel
theorem clip_root10011101000000100 : checkedClip polygon_root1001110100000010 [-1317817777, 10000000000, -181637752] (-1) = .ok polygon_root10011101000000100 := by decide +kernel
theorem clip_root10011101000000000 : checkedClip polygon_root1001110100000000 [3105824453, 10000000000, -7119363790] (-1) = .ok polygon_root10011101000000000 := by decide +kernel
theorem clip_root1001110100000000 : checkedClip polygon_root100111010000000 [-6310549894, 10000000000, 7605885081] (-1) = .ok polygon_root1001110100000000 := by decide +kernel
theorem clip_root1001110100000 : checkedClip polygon_root100111010000 [-930535273, 10000000000, -807920296] (-1) = .ok polygon_root1001110100000 := by decide +kernel
theorem clip_root1001110100 : checkedClip polygon_root100111010 [-7894075091, 10000000000, 9983131894] (-1) = .ok polygon_root1001110100 := by decide +kernel
theorem clip_root100111010 : checkedClip polygon_root10011101 [245203625, 10000000000, -2672328908] (-1) = .ok polygon_root100111010 := by decide +kernel
theorem clip_root100111000 : checkedClip polygon_root10011100 [-898278872, 10000000000, -707919690] (-1) = .ok polygon_root100111000 := by decide +kernel
theorem clip_root1001110 : checkedClip polygon_root100111 [-1303079678, 10000000000, -288917018] (-1) = .ok polygon_root1001110 := by decide +kernel
theorem clip_root100101100 : checkedClip polygon_root10010110 [-6175354679, 3530306796, 10000000000] (-1) = .ok polygon_root100101100 := by decide +kernel
theorem clip_root10010110 : checkedClip polygon_root1001011 [-1550091565, 10000000000, 321704776] (-1) = .ok polygon_root10010110 := by decide +kernel
theorem clip_root100100111000 : checkedClip polygon_root10010011100 [-1085527743, -10000000000, 4384740921] (-1) = .ok polygon_root100100111000 := by decide +kernel
theorem clip_root1001001110 : checkedClip polygon_root100100111 [-2737899160, -10000000000, 7101928301] (-1) = .ok polygon_root1001001110 := by decide +kernel
theorem clip_root10010011001100000000 : checkedClip polygon_root1001001100110000000 [-6757116364, 3441131141, 10000000000] (-1) = .ok polygon_root10010011001100000000 := by decide +kernel
theorem clip_root1001001100110000000 : checkedClip polygon_root100100110011000000 [-1607648440, 10000000000, 215984444] (-1) = .ok polygon_root1001001100110000000 := by decide +kernel
theorem clip_root1001001100110000 : checkedClip polygon_root100100110011000 [-1532963061, 10000000000, 96422989] (-1) = .ok polygon_root1001001100110000 := by decide +kernel
theorem clip_root10010011001100 : checkedClip polygon_root1001001100110 [-1558393863, 10000000000, 135516370] (-1) = .ok polygon_root10010011001100 := by decide +kernel
theorem clip_root100100110010 : checkedClip polygon_root10010011001 [-5267486770, -5976565302, 10000000000] (-1) = .ok polygon_root100100110010 := by decide +kernel
theorem clip_root100100110000100 : checkedClip polygon_root10010011000010 [277379291, -10000000000, 1917233272] (-1) = .ok polygon_root100100110000100 := by decide +kernel
theorem clip_root1001001100000 : checkedClip polygon_root100100110000 [1103450679, -10000000000, 672082829] (-1) = .ok polygon_root1001001100000 := by decide +kernel
theorem clip_root100100110000 : checkedClip polygon_root10010011000 [1403394748, -10000000000, 133505046] (-1) = .ok polygon_root100100110000 := by decide +kernel
theorem clip_root1001001100 : checkedClip polygon_root100100110 [1356401089, -10000000000, 97484015] (-1) = .ok polygon_root1001001100 := by decide +kernel
theorem clip_root1001001000100 : checkedClip polygon_root100100100010 [2198523363, -10000000000, -1264800279] (-1) = .ok polygon_root1001001000100 := by decide +kernel
theorem clip_root100100100000000 : checkedClip polygon_root10010010000000 [-658340209, -10000000000, 3925387852] (-1) = .ok polygon_root100100100000000 := by decide +kernel
theorem clip_root1001001000000 : checkedClip polygon_root100100100000 [762166707, -10000000000, 1213234843] (-1) = .ok polygon_root1001001000000 := by decide +kernel
theorem clip_root10010010000 : checkedClip polygon_root1001001000 [-5789858736, 2394676607, 10000000000] (-1) = .ok polygon_root10010010000 := by decide +kernel
theorem clip_root1001001000 : checkedClip polygon_root100100100 [-1772830852, -10000000000, 5797483324] (-1) = .ok polygon_root1001001000 := by decide +kernel
theorem clip_root1001000000000100 : checkedClip polygon_root100100000000010 [-2738427534, 10000000000, -38436790] (-1) = .ok polygon_root1001000000000100 := by decide +kernel
theorem clip_root1001000000000 : checkedClip polygon_root100100000000 [729104392, -10000000000, 1783745655] (-1) = .ok polygon_root1001000000000 := by decide +kernel
theorem clip_root100100000000 : checkedClip polygon_root10010000000 [1273191155, -10000000000, 806863452] (-1) = .ok polygon_root100100000000 := by decide +kernel
theorem clip_root1001000000 : checkedClip polygon_root100100000 [1335265957, -10000000000, 689173252] (-1) = .ok polygon_root1001000000 := by decide +kernel
theorem clip_root1001000 : checkedClip polygon_root100100 [1319599107, -10000000000, 611033667] (-1) = .ok polygon_root1001000 := by decide +kernel
theorem clip_root10010 : checkedClip polygon_root1001 [-779363486, -10000000000, 3560367599] (-1) = .ok polygon_root10010 := by decide +kernel
theorem clip_root1000110 : checkedClip polygon_root100011 [-2559156021, 10000000000, -338717166] (-1) = .ok polygon_root1000110 := by decide +kernel
theorem clip_root100010100 : checkedClip polygon_root10001010 [7126465647, -10000000000, -7228462159] (-1) = .ok polygon_root100010100 := by decide +kernel
theorem clip_root10001010 : checkedClip polygon_root1000101 [8183828151, -5907346655, -10000000000] (-1) = .ok polygon_root10001010 := by decide +kernel
theorem clip_root10001001000000 : checkedClip polygon_root1000100100000 [2579629485, -10000000000, -1548416651] (-1) = .ok polygon_root10001001000000 := by decide +kernel
theorem clip_root1000100100000 : checkedClip polygon_root100010010000 [8113206579, -10000000000, -9681528908] (-1) = .ok polygon_root1000100100000 := by decide +kernel
theorem clip_root10001001000 : checkedClip polygon_root1000100100 [2061888462, -10000000000, -864063583] (-1) = .ok polygon_root10001001000 := by decide +kernel
theorem clip_root1000100010 : checkedClip polygon_root100010001 [7841278534, -2945641337, -10000000000] (-1) = .ok polygon_root1000100010 := by decide +kernel
theorem clip_root10001000010000000000 : checkedClip polygon_root1000100001000000000 [111908879, 10000000000, -2221168932] (-1) = .ok polygon_root10001000010000000000 := by decide +kernel
theorem clip_root1000100001000000000 : checkedClip polygon_root100010000100000000 [-977726377, 10000000000, -718103174] (-1) = .ok polygon_root1000100001000000000 := by decide +kernel
theorem clip_root10001000010000000 : checkedClip polygon_root1000100001000000 [-1188943998, 10000000000, -429018243] (-1) = .ok polygon_root10001000010000000 := by decide +kernel
theorem clip_root100010000100000 : checkedClip polygon_root10001000010000 [4119383087, -10000000000, -3625621777] (-1) = .ok polygon_root100010000100000 := by decide +kernel
theorem clip_root1000100001000 : checkedClip polygon_root100010000100 [-137090337, 10000000000, -1912647287] (-1) = .ok polygon_root1000100001000 := by decide +kernel
theorem clip_root100010000010 : checkedClip polygon_root10001000001 [7403329344, -1637958122, -10000000000] (-1) = .ok polygon_root100010000010 := by decide +kernel
theorem clip_root1000100000010 : checkedClip polygon_root100010000001 [-739142541, 10000000000, -775550411] (-1) = .ok polygon_root1000100000010 := by decide +kernel
theorem clip_root10001000000000010 : checkedClip polygon_root1000100000000001 [-430221548, 10000000000, -1141299150] (-1) = .ok polygon_root10001000000000010 := by decide +kernel
theorem clip_root1000100000000000100 : checkedClip polygon_root100010000000000010 [-255595504, 10000000000, -1429160998] (-1) = .ok polygon_root1000100000000000100 := by decide +kernel
theorem clip_root10001000000000000 : checkedClip polygon_root1000100000000000 [7648722000, -5839621024, -10000000000] (-1) = .ok polygon_root10001000000000000 := by decide +kernel
theorem clip_root100010000000000 : checkedClip polygon_root10001000000000 [-842161085, 10000000000, -764199167] (-1) = .ok polygon_root100010000000000 := by decide +kernel
theorem clip_root1000100000000 : checkedClip polygon_root100010000000 [-817112772, 10000000000, -803788299] (-1) = .ok polygon_root1000100000000 := by decide +kernel
theorem clip_root100010000000 : checkedClip polygon_root10001000000 [5628625545, 8890337844, -10000000000] (-1) = .ok polygon_root100010000000 := by decide +kernel
theorem clip_root10001000000 : checkedClip polygon_root1000100000 [-649815865, 10000000000, -1053319196] (-1) = .ok polygon_root10001000000 := by decide +kernel
theorem clip_root100010000 : checkedClip polygon_root10001000 [-1994158350, 10000000000, 576891643] (-1) = .ok polygon_root100010000 := by decide +kernel
theorem clip_root1000100 : checkedClip polygon_root100010 [-1357288802, 10000000000, -594384592] (-1) = .ok polygon_root1000100 := by decide +kernel
theorem clip_root100010 : checkedClip polygon_root10001 [-2156580782, 10000000000, -9173461] (-1) = .ok polygon_root100010 := by decide +kernel
theorem clip_root10000110 : checkedClip polygon_root1000011 [2951173922, -10000000000, -1436808441] (-1) = .ok polygon_root10000110 := by decide +kernel
theorem clip_root1000010 : checkedClip polygon_root100001 [2428412305, -10000000000, -237595290] (-1) = .ok polygon_root1000010 := by decide +kernel
theorem clip_root10000010 : checkedClip polygon_root1000001 [-236755147, 10000000000, -1283646526] (-1) = .ok polygon_root10000010 := by decide +kernel
theorem clip_root1000000010 : checkedClip polygon_root100000001 [-444756116, 10000000000, -775516438] (-1) = .ok polygon_root1000000010 := by decide +kernel
theorem clip_root100000000110 : checkedClip polygon_root10000000011 [2448311216, -10000000000, -252084299] (-1) = .ok polygon_root100000000110 := by decide +kernel
theorem clip_root100000000100 : checkedClip polygon_root10000000010 [2974883943, -10000000000, -1191824811] (-1) = .ok polygon_root100000000100 := by decide +kernel
theorem clip_root100000000010 : checkedClip polygon_root10000000001 [2445670124, -10000000000, -246382961] (-1) = .ok polygon_root100000000010 := by decide +kernel
theorem clip_root100000000001100 : checkedClip polygon_root10000000000110 [2829228220, -10000000000, -1058025293] (-1) = .ok polygon_root100000000001100 := by decide +kernel
theorem clip_root1000000000010 : checkedClip polygon_root100000000001 [2374687379, -10000000000, -250567198] (-1) = .ok polygon_root1000000000010 := by decide +kernel
theorem clip_root100000000000100 : checkedClip polygon_root10000000000010 [8061756237, -10000000000, -6026981571] (-1) = .ok polygon_root100000000000100 := by decide +kernel
theorem clip_root1000000000000 : checkedClip polygon_root100000000000 [1693290910, 10000000000, -3273797238] (-1) = .ok polygon_root1000000000000 := by decide +kernel
theorem clip_root10000000000 : checkedClip polygon_root1000000000 [-10000000000, 6010407301, 6208607313] (-1) = .ok polygon_root10000000000 := by decide +kernel
theorem clip_root1000000000 : checkedClip polygon_root100000000 [-4055660554, -10000000000, 4277917977] (-1) = .ok polygon_root1000000000 := by decide +kernel
theorem clip_root1000000 : checkedClip polygon_root100000 [10000000000, -8481440362, -9384142462] (-1) = .ok polygon_root1000000 := by decide +kernel
theorem clip_root1000 : checkedClip polygon_root100 [5801453554, 5573742991, -10000000000] (-1) = .ok polygon_root1000 := by decide +kernel
theorem clip_root10 : checkedClip polygon_root1 [786407481, -10000000000, -249307592] (-1) = .ok polygon_root10 := by decide +kernel
theorem clip_root0 : checkedClip polygon_root [3253907537, -10000000000, 368231109] (-1) = .ok polygon_root0 := by decide +kernel

end
