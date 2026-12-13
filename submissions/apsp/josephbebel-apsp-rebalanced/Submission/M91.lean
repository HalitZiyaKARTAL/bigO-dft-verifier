import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 883 action evaluations
theorem part_root10000000000000_1 : K.kLeaf geometry leaf_root10000000000000 grp_root10000000000000_1 thr_root10000000000000_1 = true := by decide +kernel
theorem part_root10000000000011_4 : K.kLeaf geometry leaf_root10000000000011 grp_root10000000000011_4 thr_root10000000000011_4 = true := by decide +kernel
theorem part_root10000010_2 : K.kLeaf geometry leaf_root10000010 grp_root10000010_2 thr_root10000010_2 = true := by decide +kernel
theorem part_root100001110_2 : K.kLeaf geometry leaf_root100001110 grp_root100001110_2 thr_root100001110_2 = true := by decide +kernel
theorem part_root10001000000001_0 : K.kLeaf geometry leaf_root10001000000001 grp_root10001000000001_0 thr_root10001000000001_0 = true := by decide +kernel
theorem part_root100010000010_4 : K.kLeaf geometry leaf_root100010000010 grp_root100010000010_4 thr_root100010000010_4 = true := by decide +kernel
theorem part_root100010000100000001_0 : K.kLeaf geometry leaf_root100010000100000001 grp_root100010000100000001_0 thr_root100010000100000001_0 = true := by decide +kernel
theorem part_root10001000010001_2 : K.kLeaf geometry leaf_root10001000010001 grp_root10001000010001_2 thr_root10001000010001_2 = true := by decide +kernel
theorem part_root1000100010_4 : K.kLeaf geometry leaf_root1000100010 grp_root1000100010_4 thr_root1000100010_4 = true := by decide +kernel
theorem part_root100010010001_0 : K.kLeaf geometry leaf_root100010010001 grp_root100010010001_0 thr_root100010010001_0 = true := by decide +kernel
theorem part_root1000100101001_3 : K.kLeaf geometry leaf_root1000100101001 grp_root1000100101001_3 thr_root1000100101001_3 = true := by decide +kernel
theorem part_root100010101_1 : K.kLeaf geometry leaf_root100010101 grp_root100010101_1 thr_root100010101_1 = true := by decide +kernel
theorem part_root100100000000011_3 : K.kLeaf geometry leaf_root100100000000011 grp_root100100000000011_3 thr_root100100000000011_3 = true := by decide +kernel
theorem part_root100100100000000_1 : K.kLeaf geometry leaf_root100100100000000 grp_root100100100000000_1 thr_root100100100000000_1 = true := by decide +kernel
theorem part_root100100100001_2 : K.kLeaf geometry leaf_root100100100001 grp_root100100100001_2 thr_root100100100001_2 = true := by decide +kernel
theorem part_root1001001001_2 : K.kLeaf geometry leaf_root1001001001 grp_root1001001001_2 thr_root1001001001_2 = true := by decide +kernel
theorem part_root100100110000100_3 : K.kLeaf geometry leaf_root100100110000100 grp_root100100110000100_3 thr_root100100110000100_3 = true := by decide +kernel
theorem part_root100100110010_3 : K.kLeaf geometry leaf_root100100110010 grp_root100100110010_3 thr_root100100110010_3 = true := by decide +kernel
theorem part_root100100110011000001_1 : K.kLeaf geometry leaf_root100100110011000001 grp_root100100110011000001_1 thr_root100100110011000001_1 = true := by decide +kernel
theorem part_root1001001100111_3 : K.kLeaf geometry leaf_root1001001100111 grp_root1001001100111_3 thr_root1001001100111_3 = true := by decide +kernel
theorem part_root10010011101_2 : K.kLeaf geometry leaf_root10010011101 grp_root10010011101_2 thr_root10010011101_2 = true := by decide +kernel
theorem part_root1001110000_1 : K.kLeaf geometry leaf_root1001110000 grp_root1001110000_1 thr_root1001110000_1 = true := by decide +kernel
theorem part_root10011101000000010_0 : K.kLeaf geometry leaf_root10011101000000010 grp_root10011101000000010_0 thr_root10011101000000010_0 = true := by decide +kernel
theorem part_root10011101000000101_0 : K.kLeaf geometry leaf_root10011101000000101 grp_root10011101000000101_0 thr_root10011101000000101_0 = true := by decide +kernel
theorem part_root100111010000010011_3 : K.kLeaf geometry leaf_root100111010000010011 grp_root100111010000010011_3 thr_root100111010000010011_3 = true := by decide +kernel
theorem part_root100111010000011_1 : K.kLeaf geometry leaf_root100111010000011 grp_root100111010000011_1 thr_root100111010000011_1 = true := by decide +kernel
theorem part_root10011101001_1 : K.kLeaf geometry leaf_root10011101001 grp_root10011101001_1 thr_root10011101001_1 = true := by decide +kernel
theorem part_root10011101010001_3 : K.kLeaf geometry leaf_root10011101010001 grp_root10011101010001_3 thr_root10011101010001_3 = true := by decide +kernel
theorem part_root10011101011_1 : K.kLeaf geometry leaf_root10011101011 grp_root10011101011_1 thr_root10011101011_1 = true := by decide +kernel
theorem part_root1001110110000101_1 : K.kLeaf geometry leaf_root1001110110000101 grp_root1001110110000101_1 thr_root1001110110000101_1 = true := by decide +kernel
theorem part_root10011101100010000000001_4 : K.kLeaf geometry leaf_root10011101100010000000001 grp_root10011101100010000000001_4 thr_root10011101100010000000001_4 = true := by decide +kernel
theorem part_root10011101110_0 : K.kLeaf geometry leaf_root10011101110 grp_root10011101110_0 thr_root10011101110_0 = true := by decide +kernel
theorem part_root10011111_2 : K.kLeaf geometry leaf_root10011111 grp_root10011111_2 thr_root10011111_2 = true := by decide +kernel
theorem part_root1011000000000_6 : K.kLeaf geometry leaf_root1011000000000 grp_root1011000000000_6 thr_root1011000000000_6 = true := by decide +kernel
theorem part_root10110001_0 : K.kLeaf geometry leaf_root10110001 grp_root10110001_0 thr_root10110001_0 = true := by decide +kernel
theorem part_root11101_0 : K.kLeaf geometry leaf_root11101 grp_root11101_0 thr_root11101_0 = true := by decide +kernel

end
