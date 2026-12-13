import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 868 action evaluations
theorem part_root10000000000000_3 : K.kLeaf geometry leaf_root10000000000000 grp_root10000000000000_3 thr_root10000000000000_3 = true := by decide +kernel
theorem part_root100000000001100_0 : K.kLeaf geometry leaf_root100000000001100 grp_root100000000001100_0 thr_root100000000001100_0 = true := by decide +kernel
theorem part_root100000110_1 : K.kLeaf geometry leaf_root100000110 grp_root100000110_1 thr_root100000110_1 = true := by decide +kernel
theorem part_root100001111_0 : K.kLeaf geometry leaf_root100001111 grp_root100001111_0 thr_root100001111_0 = true := by decide +kernel
theorem part_root10001000000001_2 : K.kLeaf geometry leaf_root10001000000001 grp_root10001000000001_2 thr_root10001000000001_2 = true := by decide +kernel
theorem part_root100010000011_1 : K.kLeaf geometry leaf_root100010000011 grp_root100010000011_1 thr_root100010000011_1 = true := by decide +kernel
theorem part_root100010000100000001_2 : K.kLeaf geometry leaf_root100010000100000001 grp_root100010000100000001_2 thr_root100010000100000001_2 = true := by decide +kernel
theorem part_root1000100001001_0 : K.kLeaf geometry leaf_root1000100001001 grp_root1000100001001_0 thr_root1000100001001_0 = true := by decide +kernel
theorem part_root1000100011_1 : K.kLeaf geometry leaf_root1000100011 grp_root1000100011_1 thr_root1000100011_1 = true := by decide +kernel
theorem part_root100010010001_2 : K.kLeaf geometry leaf_root100010010001 grp_root100010010001_2 thr_root100010010001_2 = true := by decide +kernel
theorem part_root100010010101_0 : K.kLeaf geometry leaf_root100010010101 grp_root100010010101_0 thr_root100010010101_0 = true := by decide +kernel
theorem part_root10001011_0 : K.kLeaf geometry leaf_root10001011 grp_root10001011_0 thr_root10001011_0 = true := by decide +kernel
theorem part_root100100000000011_5 : K.kLeaf geometry leaf_root100100000000011 grp_root100100000000011_5 thr_root100100000000011_5 = true := by decide +kernel
theorem part_root100100100000000_3 : K.kLeaf geometry leaf_root100100100000000 grp_root100100100000000_3 thr_root100100100000000_3 = true := by decide +kernel
theorem part_root1001001000100_0 : K.kLeaf geometry leaf_root1001001000100 grp_root1001001000100_0 thr_root1001001000100_0 = true := by decide +kernel
theorem part_root1001001010_1 : K.kLeaf geometry leaf_root1001001010 grp_root1001001010_1 thr_root1001001010_1 = true := by decide +kernel
theorem part_root100100110000100_5 : K.kLeaf geometry leaf_root100100110000100 grp_root100100110000100_5 thr_root100100110000100_5 = true := by decide +kernel
theorem part_root10010011001100000000_1 : K.kLeaf geometry leaf_root10010011001100000000 grp_root10010011001100000000_1 thr_root10010011001100000000_1 = true := by decide +kernel
theorem part_root10010011001100001_0 : K.kLeaf geometry leaf_root10010011001100001 grp_root10010011001100001_0 thr_root10010011001100001_0 = true := by decide +kernel
theorem part_root1001001101_1 : K.kLeaf geometry leaf_root1001001101 grp_root1001001101_1 thr_root1001001101_1 = true := by decide +kernel
theorem part_root1001001111_0 : K.kLeaf geometry leaf_root1001001111 grp_root1001001111_0 thr_root1001001111_0 = true := by decide +kernel
theorem part_root1001110000_3 : K.kLeaf geometry leaf_root1001110000 grp_root1001110000_3 thr_root1001110000_3 = true := by decide +kernel
theorem part_root10011101000000010_2 : K.kLeaf geometry leaf_root10011101000000010 grp_root10011101000000010_2 thr_root10011101000000010_2 = true := by decide +kernel
theorem part_root1001110100000011_1 : K.kLeaf geometry leaf_root1001110100000011 grp_root1001110100000011_1 thr_root1001110100000011_1 = true := by decide +kernel
theorem part_root100111010000010100_1 : K.kLeaf geometry leaf_root100111010000010100 grp_root100111010000010100_1 thr_root100111010000010100_1 = true := by decide +kernel
theorem part_root1001110100001_0 : K.kLeaf geometry leaf_root1001110100001 grp_root1001110100001_0 thr_root1001110100001_0 = true := by decide +kernel
theorem part_root10011101010000000_0 : K.kLeaf geometry leaf_root10011101010000000 grp_root10011101010000000_0 thr_root10011101010000000_0 = true := by decide +kernel
theorem part_root1001110101001_1 : K.kLeaf geometry leaf_root1001110101001 grp_root1001110101001_1 thr_root1001110101001_1 = true := by decide +kernel
theorem part_root100111011000000_0 : K.kLeaf geometry leaf_root100111011000000 grp_root100111011000000_0 thr_root100111011000000_0 = true := by decide +kernel
theorem part_root1001110110000101_3 : K.kLeaf geometry leaf_root1001110110000101 grp_root1001110110000101_3 thr_root1001110110000101_3 = true := by decide +kernel
theorem part_root100111011000100000001_0 : K.kLeaf geometry leaf_root100111011000100000001 grp_root100111011000100000001_0 thr_root100111011000100000001_0 = true := by decide +kernel
theorem part_root10011101110_2 : K.kLeaf geometry leaf_root10011101110 grp_root10011101110_2 thr_root10011101110_2 = true := by decide +kernel
theorem part_root101001_0 : K.kLeaf geometry leaf_root101001 grp_root101001_0 thr_root101001_0 = true := by decide +kernel
theorem part_root101101_0 : K.kLeaf geometry leaf_root101101 grp_root101101_0 thr_root101101_0 = true := by decide +kernel
theorem part_root1111_0 : K.kLeaf geometry leaf_root1111 grp_root1111_0 thr_root1111_0 = true := by decide +kernel
theorem part_root10000000000101_0 : K.kLeaf geometry leaf_root10000000000101 grp_root10000000000101_0 thr_root10000000000101_0 = true := by decide +kernel

end
