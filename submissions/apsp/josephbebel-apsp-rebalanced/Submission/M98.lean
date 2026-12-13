import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 35 reference groups, 867 action evaluations
theorem part_root100000000000100_3 : K.kLeaf geometry leaf_root100000000000100 grp_root100000000000100_3 thr_root100000000000100_3 = true := by decide +kernel
theorem part_root100000000011_0 : K.kLeaf geometry leaf_root100000000011 grp_root100000000011_0 thr_root100000000011_0 = true := by decide +kernel
theorem part_root100001100_0 : K.kLeaf geometry leaf_root100001100 grp_root100001100_0 thr_root100001100_0 = true := by decide +kernel
theorem part_root100010000000000001_0 : K.kLeaf geometry leaf_root100010000000000001 grp_root100010000000000001_0 thr_root100010000000000001_0 = true := by decide +kernel
theorem part_root1000100000001_3 : K.kLeaf geometry leaf_root1000100000001 grp_root1000100000001_3 thr_root1000100000001_3 = true := by decide +kernel
theorem part_root100010000100000000000_2 : K.kLeaf geometry leaf_root100010000100000000000 grp_root100010000100000000000_2 thr_root100010000100000000000_2 = true := by decide +kernel
theorem part_root1000100001000001_1 : K.kLeaf geometry leaf_root1000100001000001 grp_root1000100001000001_1 thr_root1000100001000001_1 = true := by decide +kernel
theorem part_root100010000101_2 : K.kLeaf geometry leaf_root100010000101 grp_root100010000101_2 thr_root100010000101_2 = true := by decide +kernel
theorem part_root10001001000000_3 : K.kLeaf geometry leaf_root10001001000000 grp_root10001001000000_3 thr_root10001001000000_3 = true := by decide +kernel
theorem part_root10001001001_3 : K.kLeaf geometry leaf_root10001001001 grp_root10001001001_3 thr_root10001001001_3 = true := by decide +kernel
theorem part_root10001001011_2 : K.kLeaf geometry leaf_root10001001011 grp_root10001001011_2 thr_root10001001011_2 = true := by decide +kernel
theorem part_root10010000000000_0 : K.kLeaf geometry leaf_root10010000000000 grp_root10010000000000_0 thr_root10010000000000_0 = true := by decide +kernel
theorem part_root10010000001_2 : K.kLeaf geometry leaf_root10010000001 grp_root10010000001_2 thr_root10010000001_2 = true := by decide +kernel
theorem part_root100100100000001_1 : K.kLeaf geometry leaf_root100100100000001 grp_root100100100000001_1 thr_root100100100000001_1 = true := by decide +kernel
theorem part_root1001001000101_0 : K.kLeaf geometry leaf_root1001001000101 grp_root1001001000101_0 thr_root1001001000101_0 = true := by decide +kernel
theorem part_root1001001011_3 : K.kLeaf geometry leaf_root1001001011 grp_root1001001011_3 thr_root1001001011_3 = true := by decide +kernel
theorem part_root10010011000011_1 : K.kLeaf geometry leaf_root10010011000011 grp_root10010011000011_1 thr_root10010011000011_1 = true := by decide +kernel
theorem part_root100100110011000000010_1 : K.kLeaf geometry leaf_root100100110011000000010 grp_root100100110011000000010_1 thr_root100100110011000000010_1 = true := by decide +kernel
theorem part_root100100110011001_1 : K.kLeaf geometry leaf_root100100110011001 grp_root100100110011001_1 thr_root100100110011001_1 = true := by decide +kernel
theorem part_root100100111000_2 : K.kLeaf geometry leaf_root100100111000 grp_root100100111000_2 thr_root100100111000_2 = true := by decide +kernel
theorem part_root100101100_2 : K.kLeaf geometry leaf_root100101100 grp_root100101100_2 thr_root100101100_2 = true := by decide +kernel
theorem part_root100111001_2 : K.kLeaf geometry leaf_root100111001 grp_root100111001_2 thr_root100111001_2 = true := by decide +kernel
theorem part_root10011101000000011_2 : K.kLeaf geometry leaf_root10011101000000011 grp_root10011101000000011_2 thr_root10011101000000011_2 = true := by decide +kernel
theorem part_root10011101000001000_2 : K.kLeaf geometry leaf_root10011101000001000 grp_root10011101000001000_2 thr_root10011101000001000_2 = true := by decide +kernel
theorem part_root100111010000010101_0 : K.kLeaf geometry leaf_root100111010000010101 grp_root100111010000010101_0 thr_root100111010000010101_0 = true := by decide +kernel
theorem part_root10011101000100_2 : K.kLeaf geometry leaf_root10011101000100 grp_root10011101000100_2 thr_root10011101000100_2 = true := by decide +kernel
theorem part_root10011101010000001_0 : K.kLeaf geometry leaf_root10011101010000001 grp_root10011101010000001_0 thr_root10011101010000001_0 = true := by decide +kernel
theorem part_root1001110101010_4 : K.kLeaf geometry leaf_root1001110101010 grp_root1001110101010_4 thr_root1001110101010_4 = true := by decide +kernel
theorem part_root100111011000001_1 : K.kLeaf geometry leaf_root100111011000001 grp_root100111011000001_1 thr_root100111011000001_1 = true := by decide +kernel
theorem part_root10011101100010000000000_1 : K.kLeaf geometry leaf_root10011101100010000000000 grp_root10011101100010000000000_1 thr_root10011101100010000000000_1 = true := by decide +kernel
theorem part_root1001110110001001_0 : K.kLeaf geometry leaf_root1001110110001001 grp_root1001110110001001_0 thr_root1001110110001001_0 = true := by decide +kernel
theorem part_root100111100_0 : K.kLeaf geometry leaf_root100111100 grp_root100111100_0 thr_root100111100_0 = true := by decide +kernel
theorem part_root10001000000000011_1 : K.kLeaf geometry leaf_root10001000000000011 grp_root10001000000000011_1 thr_root10001000000000011_1 = true := by decide +kernel
theorem part_root1011000000000_1 : K.kLeaf geometry leaf_root1011000000000 grp_root1011000000000_1 thr_root1011000000000_1 = true := by decide +kernel
theorem part_root10001000000000010_2 : K.kLeaf geometry leaf_root10001000000000010 grp_root10001000000000010_2 thr_root10001000000000010_2 = true := by decide +kernel

end
