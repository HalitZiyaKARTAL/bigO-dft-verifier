import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 868 action evaluations
theorem part_root100000000000100_1 : K.kLeaf geometry leaf_root100000000000100 grp_root100000000000100_1 thr_root100000000000100_1 = true := by decide +kernel
theorem part_root100000000001101_0 : K.kLeaf geometry leaf_root100000000001101 grp_root100000000001101_0 thr_root100000000001101_0 = true := by decide +kernel
theorem part_root100000110_4 : K.kLeaf geometry leaf_root100000110 grp_root100000110_4 thr_root100000110_4 = true := by decide +kernel
theorem part_root100010000000000000_2 : K.kLeaf geometry leaf_root100010000000000000 grp_root100010000000000000_2 thr_root100010000000000000_2 = true := by decide +kernel
theorem part_root1000100000001_1 : K.kLeaf geometry leaf_root1000100000001 grp_root1000100000001_1 thr_root1000100000001_1 = true := by decide +kernel
theorem part_root100010000100000000000_0 : K.kLeaf geometry leaf_root100010000100000000000 grp_root100010000100000000000_0 thr_root100010000100000000000_0 = true := by decide +kernel
theorem part_root10001000010000001_2 : K.kLeaf geometry leaf_root10001000010000001 grp_root10001000010000001_2 thr_root10001000010000001_2 = true := by decide +kernel
theorem part_root100010000101_0 : K.kLeaf geometry leaf_root100010000101 grp_root100010000101_0 thr_root100010000101_0 = true := by decide +kernel
theorem part_root10001001000000_1 : K.kLeaf geometry leaf_root10001001000000 grp_root10001001000000_1 thr_root10001001000000_1 = true := by decide +kernel
theorem part_root10001001001_1 : K.kLeaf geometry leaf_root10001001001 grp_root10001001001_1 thr_root10001001001_1 = true := by decide +kernel
theorem part_root10001001011_0 : K.kLeaf geometry leaf_root10001001011 grp_root10001001011_0 thr_root10001001011_0 = true := by decide +kernel
theorem part_root10001100_0 : K.kLeaf geometry leaf_root10001100 grp_root10001100_0 thr_root10001100_0 = true := by decide +kernel
theorem part_root10010000001_0 : K.kLeaf geometry leaf_root10010000001 grp_root10010000001_0 thr_root10010000001_0 = true := by decide +kernel
theorem part_root100100100000000_6 : K.kLeaf geometry leaf_root100100100000000 grp_root100100100000000_6 thr_root100100100000000_6 = true := by decide +kernel
theorem part_root1001001000100_3 : K.kLeaf geometry leaf_root1001001000100 grp_root1001001000100_3 thr_root1001001000100_3 = true := by decide +kernel
theorem part_root1001001011_1 : K.kLeaf geometry leaf_root1001001011 grp_root1001001011_1 thr_root1001001011_1 = true := by decide +kernel
theorem part_root100100110000101_2 : K.kLeaf geometry leaf_root100100110000101 grp_root100100110000101_2 thr_root100100110000101_2 = true := by decide +kernel
theorem part_root10010011001100000000_4 : K.kLeaf geometry leaf_root10010011001100000000 grp_root10010011001100000000_4 thr_root10010011001100000000_4 = true := by decide +kernel
theorem part_root1001001100110001_2 : K.kLeaf geometry leaf_root1001001100110001 grp_root1001001100110001_2 thr_root1001001100110001_2 = true := by decide +kernel
theorem part_root100100111000_0 : K.kLeaf geometry leaf_root100100111000 grp_root100100111000_0 thr_root100100111000_0 = true := by decide +kernel
theorem part_root100101100_0 : K.kLeaf geometry leaf_root100101100 grp_root100101100_0 thr_root100101100_0 = true := by decide +kernel
theorem part_root100111001_0 : K.kLeaf geometry leaf_root100111001 grp_root100111001_0 thr_root100111001_0 = true := by decide +kernel
theorem part_root10011101000000011_0 : K.kLeaf geometry leaf_root10011101000000011 grp_root10011101000000011_0 thr_root10011101000000011_0 = true := by decide +kernel
theorem part_root10011101000001000_0 : K.kLeaf geometry leaf_root10011101000001000 grp_root10011101000001000_0 thr_root10011101000001000_0 = true := by decide +kernel
theorem part_root100111010000010100_4 : K.kLeaf geometry leaf_root100111010000010100 grp_root100111010000010100_4 thr_root100111010000010100_4 = true := by decide +kernel
theorem part_root10011101000100_0 : K.kLeaf geometry leaf_root10011101000100 grp_root10011101000100_0 thr_root10011101000100_0 = true := by decide +kernel
theorem part_root10011101010000000_3 : K.kLeaf geometry leaf_root10011101010000000 grp_root10011101010000000_3 thr_root10011101010000000_3 = true := by decide +kernel
theorem part_root1001110101010_2 : K.kLeaf geometry leaf_root1001110101010 grp_root1001110101010_2 thr_root1001110101010_2 = true := by decide +kernel
theorem part_root100111011000000_3 : K.kLeaf geometry leaf_root100111011000000 grp_root100111011000000_3 thr_root100111011000000_3 = true := by decide +kernel
theorem part_root100111011000011_2 : K.kLeaf geometry leaf_root100111011000011 grp_root100111011000011_2 thr_root100111011000011_2 = true := by decide +kernel
theorem part_root100111011000100001_0 : K.kLeaf geometry leaf_root100111011000100001 grp_root100111011000100001_0 thr_root100111011000100001_0 = true := by decide +kernel
theorem part_root10011101111_2 : K.kLeaf geometry leaf_root10011101111 grp_root10011101111_2 thr_root10011101111_2 = true := by decide +kernel
theorem part_root1000100000000000101_0 : K.kLeaf geometry leaf_root1000100000000000101 grp_root1000100000000000101_0 thr_root1000100000000000101_0 = true := by decide +kernel
theorem part_root100110_0 : K.kLeaf geometry leaf_root100110 grp_root100110_0 thr_root100110_0 = true := by decide +kernel
theorem part_root10001000000000010_0 : K.kLeaf geometry leaf_root10001000000000010 grp_root10001000000000010_0 thr_root10001000000000010_0 = true := by decide +kernel
theorem part_root1000010_0 : K.kLeaf geometry leaf_root1000010 grp_root1000010_0 thr_root1000010_0 = true := by decide +kernel

end
