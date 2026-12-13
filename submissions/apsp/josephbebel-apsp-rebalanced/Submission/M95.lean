import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 868 action evaluations
theorem part_root100000000000100_0 : K.kLeaf geometry leaf_root100000000000100 grp_root100000000000100_0 thr_root100000000000100_0 = true := by decide +kernel
theorem part_root100000000001100_2 : K.kLeaf geometry leaf_root100000000001100 grp_root100000000001100_2 thr_root100000000001100_2 = true := by decide +kernel
theorem part_root100000110_3 : K.kLeaf geometry leaf_root100000110 grp_root100000110_3 thr_root100000110_3 = true := by decide +kernel
theorem part_root100010000000000000_1 : K.kLeaf geometry leaf_root100010000000000000 grp_root100010000000000000_1 thr_root100010000000000000_1 = true := by decide +kernel
theorem part_root1000100000001_0 : K.kLeaf geometry leaf_root1000100000001 grp_root1000100000001_0 thr_root1000100000001_0 = true := by decide +kernel
theorem part_root100010000011_3 : K.kLeaf geometry leaf_root100010000011 grp_root100010000011_3 thr_root100010000011_3 = true := by decide +kernel
theorem part_root10001000010000001_1 : K.kLeaf geometry leaf_root10001000010000001 grp_root10001000010000001_1 thr_root10001000010000001_1 = true := by decide +kernel
theorem part_root1000100001001_2 : K.kLeaf geometry leaf_root1000100001001 grp_root1000100001001_2 thr_root1000100001001_2 = true := by decide +kernel
theorem part_root10001001000000_0 : K.kLeaf geometry leaf_root10001001000000 grp_root10001001000000_0 thr_root10001001000000_0 = true := by decide +kernel
theorem part_root10001001001_0 : K.kLeaf geometry leaf_root10001001001 grp_root10001001001_0 thr_root10001001001_0 = true := by decide +kernel
theorem part_root100010010101_2 : K.kLeaf geometry leaf_root100010010101 grp_root100010010101_2 thr_root100010010101_2 = true := by decide +kernel
theorem part_root10001011_2 : K.kLeaf geometry leaf_root10001011 grp_root10001011_2 thr_root10001011_2 = true := by decide +kernel
theorem part_root100100000001_0 : K.kLeaf geometry leaf_root100100000001 grp_root100100000001_0 thr_root100100000001_0 = true := by decide +kernel
theorem part_root100100100000000_5 : K.kLeaf geometry leaf_root100100100000000 grp_root100100100000000_5 thr_root100100100000000_5 = true := by decide +kernel
theorem part_root1001001000100_2 : K.kLeaf geometry leaf_root1001001000100 grp_root1001001000100_2 thr_root1001001000100_2 = true := by decide +kernel
theorem part_root1001001011_0 : K.kLeaf geometry leaf_root1001001011 grp_root1001001011_0 thr_root1001001011_0 = true := by decide +kernel
theorem part_root100100110000101_1 : K.kLeaf geometry leaf_root100100110000101 grp_root100100110000101_1 thr_root100100110000101_1 = true := by decide +kernel
theorem part_root10010011001100000000_3 : K.kLeaf geometry leaf_root10010011001100000000 grp_root10010011001100000000_3 thr_root10010011001100000000_3 = true := by decide +kernel
theorem part_root1001001100110001_1 : K.kLeaf geometry leaf_root1001001100110001 grp_root1001001100110001_1 thr_root1001001100110001_1 = true := by decide +kernel
theorem part_root1001001101_3 : K.kLeaf geometry leaf_root1001001101 grp_root1001001101_3 thr_root1001001101_3 = true := by decide +kernel
theorem part_root1001001111_2 : K.kLeaf geometry leaf_root1001001111 grp_root1001001111_2 thr_root1001001111_2 = true := by decide +kernel
theorem part_root1001110001_0 : K.kLeaf geometry leaf_root1001110001 grp_root1001110001_0 thr_root1001110001_0 = true := by decide +kernel
theorem part_root10011101000000010_4 : K.kLeaf geometry leaf_root10011101000000010 grp_root10011101000000010_4 thr_root10011101000000010_4 = true := by decide +kernel
theorem part_root1001110100000011_3 : K.kLeaf geometry leaf_root1001110100000011 grp_root1001110100000011_3 thr_root1001110100000011_3 = true := by decide +kernel
theorem part_root100111010000010100_3 : K.kLeaf geometry leaf_root100111010000010100 grp_root100111010000010100_3 thr_root100111010000010100_3 = true := by decide +kernel
theorem part_root1001110100001_2 : K.kLeaf geometry leaf_root1001110100001 grp_root1001110100001_2 thr_root1001110100001_2 = true := by decide +kernel
theorem part_root10011101010000000_2 : K.kLeaf geometry leaf_root10011101010000000 grp_root10011101010000000_2 thr_root10011101010000000_2 = true := by decide +kernel
theorem part_root1001110101010_1 : K.kLeaf geometry leaf_root1001110101010 grp_root1001110101010_1 thr_root1001110101010_1 = true := by decide +kernel
theorem part_root100111011000000_2 : K.kLeaf geometry leaf_root100111011000000 grp_root100111011000000_2 thr_root100111011000000_2 = true := by decide +kernel
theorem part_root100111011000011_1 : K.kLeaf geometry leaf_root100111011000011 grp_root100111011000011_1 thr_root100111011000011_1 = true := by decide +kernel
theorem part_root1001110110001000001_0 : K.kLeaf geometry leaf_root1001110110001000001 grp_root1001110110001000001_0 thr_root1001110110001000001_0 = true := by decide +kernel
theorem part_root10011101111_1 : K.kLeaf geometry leaf_root10011101111 grp_root10011101111_1 thr_root10011101111_1 = true := by decide +kernel
theorem part_root10001000000000001001_0 : K.kLeaf geometry leaf_root10001000000000001001 grp_root10001000000000001001_0 thr_root10001000000000001001_0 = true := by decide +kernel
theorem part_root10001000000100_2 : K.kLeaf geometry leaf_root10001000000100 grp_root10001000000100_2 thr_root10001000000100_2 = true := by decide +kernel
theorem part_root10001000000000001000_3 : K.kLeaf geometry leaf_root10001000000000001000 grp_root10001000000000001000_3 thr_root10001000000000001000_3 = true := by decide +kernel
theorem part_root100000010_0 : K.kLeaf geometry leaf_root100000010 grp_root100000010_0 thr_root100000010_0 = true := by decide +kernel

end
