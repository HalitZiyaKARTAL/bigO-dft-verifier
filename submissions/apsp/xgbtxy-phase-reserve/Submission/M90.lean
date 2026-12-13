import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 883 action evaluations
theorem part_root10000000000000_0 : K.kLeaf geometry leaf_root10000000000000 grp_root10000000000000_0 thr_root10000000000000_0 = true := by decide +kernel
theorem part_root10000000000011_3 : K.kLeaf geometry leaf_root10000000000011 grp_root10000000000011_3 thr_root10000000000011_3 = true := by decide +kernel
theorem part_root10000010_1 : K.kLeaf geometry leaf_root10000010 grp_root10000010_1 thr_root10000010_1 = true := by decide +kernel
theorem part_root100001110_1 : K.kLeaf geometry leaf_root100001110 grp_root100001110_1 thr_root100001110_1 = true := by decide +kernel
theorem part_root100010000000001_0 : K.kLeaf geometry leaf_root100010000000001 grp_root100010000000001_0 thr_root100010000000001_0 = true := by decide +kernel
theorem part_root100010000010_3 : K.kLeaf geometry leaf_root100010000010 grp_root100010000010_3 thr_root100010000010_3 = true := by decide +kernel
theorem part_root1000100001000000001_0 : K.kLeaf geometry leaf_root1000100001000000001 grp_root1000100001000000001_0 thr_root1000100001000000001_0 = true := by decide +kernel
theorem part_root10001000010001_1 : K.kLeaf geometry leaf_root10001000010001 grp_root10001000010001_1 thr_root10001000010001_1 = true := by decide +kernel
theorem part_root1000100010_3 : K.kLeaf geometry leaf_root1000100010 grp_root1000100010_3 thr_root1000100010_3 = true := by decide +kernel
theorem part_root1000100100001_2 : K.kLeaf geometry leaf_root1000100100001 grp_root1000100100001_2 thr_root1000100100001_2 = true := by decide +kernel
theorem part_root1000100101001_2 : K.kLeaf geometry leaf_root1000100101001 grp_root1000100101001_2 thr_root1000100101001_2 = true := by decide +kernel
theorem part_root100010101_0 : K.kLeaf geometry leaf_root100010101 grp_root100010101_0 thr_root100010101_0 = true := by decide +kernel
theorem part_root100100000000011_2 : K.kLeaf geometry leaf_root100100000000011 grp_root100100000000011_2 thr_root100100000000011_2 = true := by decide +kernel
theorem part_root100100100000000_0 : K.kLeaf geometry leaf_root100100100000000 grp_root100100100000000_0 thr_root100100100000000_0 = true := by decide +kernel
theorem part_root100100100001_1 : K.kLeaf geometry leaf_root100100100001 grp_root100100100001_1 thr_root100100100001_1 = true := by decide +kernel
theorem part_root1001001001_1 : K.kLeaf geometry leaf_root1001001001 grp_root1001001001_1 thr_root1001001001_1 = true := by decide +kernel
theorem part_root100100110000100_2 : K.kLeaf geometry leaf_root100100110000100 grp_root100100110000100_2 thr_root100100110000100_2 = true := by decide +kernel
theorem part_root100100110010_2 : K.kLeaf geometry leaf_root100100110010 grp_root100100110010_2 thr_root100100110010_2 = true := by decide +kernel
theorem part_root100100110011000001_0 : K.kLeaf geometry leaf_root100100110011000001 grp_root100100110011000001_0 thr_root100100110011000001_0 = true := by decide +kernel
theorem part_root1001001100111_2 : K.kLeaf geometry leaf_root1001001100111 grp_root1001001100111_2 thr_root1001001100111_2 = true := by decide +kernel
theorem part_root10010011101_1 : K.kLeaf geometry leaf_root10010011101 grp_root10010011101_1 thr_root10010011101_1 = true := by decide +kernel
theorem part_root1001110000_0 : K.kLeaf geometry leaf_root1001110000 grp_root1001110000_0 thr_root1001110000_0 = true := by decide +kernel
theorem part_root10011101000000001_3 : K.kLeaf geometry leaf_root10011101000000001 grp_root10011101000000001_3 thr_root10011101000000001_3 = true := by decide +kernel
theorem part_root100111010000001001_0 : K.kLeaf geometry leaf_root100111010000001001 grp_root100111010000001001_0 thr_root100111010000001001_0 = true := by decide +kernel
theorem part_root100111010000010011_2 : K.kLeaf geometry leaf_root100111010000010011 grp_root100111010000010011_2 thr_root100111010000010011_2 = true := by decide +kernel
theorem part_root100111010000011_0 : K.kLeaf geometry leaf_root100111010000011 grp_root100111010000011_0 thr_root100111010000011_0 = true := by decide +kernel
theorem part_root10011101001_0 : K.kLeaf geometry leaf_root10011101001 grp_root10011101001_0 thr_root10011101001_0 = true := by decide +kernel
theorem part_root10011101010001_2 : K.kLeaf geometry leaf_root10011101010001 grp_root10011101010001_2 thr_root10011101010001_2 = true := by decide +kernel
theorem part_root10011101011_0 : K.kLeaf geometry leaf_root10011101011 grp_root10011101011_0 thr_root10011101011_0 = true := by decide +kernel
theorem part_root1001110110000101_0 : K.kLeaf geometry leaf_root1001110110000101 grp_root1001110110000101_0 thr_root1001110110000101_0 = true := by decide +kernel
theorem part_root10011101100010000000001_3 : K.kLeaf geometry leaf_root10011101100010000000001 grp_root10011101100010000000001_3 thr_root10011101100010000000001_3 = true := by decide +kernel
theorem part_root10011101101_2 : K.kLeaf geometry leaf_root10011101101 grp_root10011101101_2 thr_root10011101101_2 = true := by decide +kernel
theorem part_root10011111_1 : K.kLeaf geometry leaf_root10011111 grp_root10011111_1 thr_root10011111_1 = true := by decide +kernel
theorem part_root1011000000000_5 : K.kLeaf geometry leaf_root1011000000000 grp_root1011000000000_5 thr_root1011000000000_5 = true := by decide +kernel
theorem part_root10110000001_0 : K.kLeaf geometry leaf_root10110000001 grp_root10110000001_0 thr_root10110000001_0 = true := by decide +kernel
theorem part_root11100_0 : K.kLeaf geometry leaf_root11100 grp_root11100_0 thr_root11100_0 = true := by decide +kernel

end
