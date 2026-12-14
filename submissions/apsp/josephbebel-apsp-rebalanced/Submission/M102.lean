import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 868 action evaluations
theorem part_root100000000000101_3 : K.kLeaf geometry leaf_root100000000000101 grp_root100000000000101_3 thr_root100000000000101_3 = true := by decide +kernel
theorem part_root1000000001111_0 : K.kLeaf geometry leaf_root1000000001111 grp_root1000000001111_0 thr_root1000000001111_0 = true := by decide +kernel
theorem part_root100001101_1 : K.kLeaf geometry leaf_root100001101 grp_root100001101_1 thr_root100001101_1 = true := by decide +kernel
theorem part_root100010000000000011_0 : K.kLeaf geometry leaf_root100010000000000011 grp_root100010000000000011_0 thr_root100010000000000011_0 = true := by decide +kernel
theorem part_root1000100000011_3 : K.kLeaf geometry leaf_root1000100000011 grp_root1000100000011_3 thr_root1000100000011_3 = true := by decide +kernel
theorem part_root1000100001000000000010_2 : K.kLeaf geometry leaf_root1000100001000000000010 grp_root1000100001000000000010_2 thr_root1000100001000000000010_2 = true := by decide +kernel
theorem part_root100010000100001_1 : K.kLeaf geometry leaf_root100010000100001 grp_root100010000100001_1 thr_root100010000100001_1 = true := by decide +kernel
theorem part_root10001000011_2 : K.kLeaf geometry leaf_root10001000011 grp_root10001000011_2 thr_root10001000011_2 = true := by decide +kernel
theorem part_root10001001000001_2 : K.kLeaf geometry leaf_root10001001000001 grp_root10001001000001_2 thr_root10001001000001_2 = true := by decide +kernel
theorem part_root1000100101000_3 : K.kLeaf geometry leaf_root1000100101000 grp_root1000100101000_3 thr_root1000100101000_3 = true := by decide +kernel
theorem part_root100010100_0 : K.kLeaf geometry leaf_root100010100 grp_root100010100_0 thr_root100010100_0 = true := by decide +kernel
theorem part_root10010000000000_4 : K.kLeaf geometry leaf_root10010000000000 grp_root10010000000000_4 thr_root10010000000000_4 = true := by decide +kernel
theorem part_root100100001_1 : K.kLeaf geometry leaf_root100100001 grp_root100100001_1 thr_root100100001_1 = true := by decide +kernel
theorem part_root1001001000001_0 : K.kLeaf geometry leaf_root1001001000001 grp_root1001001000001_0 thr_root1001001000001_0 = true := by decide +kernel
theorem part_root100100100011_1 : K.kLeaf geometry leaf_root100100100011 grp_root100100100011_1 thr_root100100100011_1 = true := by decide +kernel
theorem part_root1001001100000_3 : K.kLeaf geometry leaf_root1001001100000 grp_root1001001100000_3 thr_root1001001100000_3 = true := by decide +kernel
theorem part_root100100110001_1 : K.kLeaf geometry leaf_root100100110001 grp_root100100110001_1 thr_root100100110001_1 = true := by decide +kernel
theorem part_root100100110011000000011_1 : K.kLeaf geometry leaf_root100100110011000000011 grp_root100100110011000000011_1 thr_root100100110011000000011_1 = true := by decide +kernel
theorem part_root10010011001101_2 : K.kLeaf geometry leaf_root10010011001101 grp_root10010011001101_2 thr_root10010011001101_2 = true := by decide +kernel
theorem part_root100100111001_1 : K.kLeaf geometry leaf_root100100111001 grp_root100100111001_1 thr_root100100111001_1 = true := by decide +kernel
theorem part_root100101101_2 : K.kLeaf geometry leaf_root100101101 grp_root100101101_2 thr_root100101101_2 = true := by decide +kernel
theorem part_root10011101000000000_3 : K.kLeaf geometry leaf_root10011101000000000 grp_root10011101000000000_3 thr_root10011101000000000_3 = true := by decide +kernel
theorem part_root1001110100000010000_2 : K.kLeaf geometry leaf_root1001110100000010000 grp_root1001110100000010000_2 thr_root1001110100000010000_2 = true := by decide +kernel
theorem part_root100111010000010010_2 : K.kLeaf geometry leaf_root100111010000010010 grp_root100111010000010010_2 thr_root100111010000010010_2 = true := by decide +kernel
theorem part_root10011101000001011_1 : K.kLeaf geometry leaf_root10011101000001011 grp_root10011101000001011_1 thr_root10011101000001011_1 = true := by decide +kernel
theorem part_root1001110100011_1 : K.kLeaf geometry leaf_root1001110100011 grp_root1001110100011_1 thr_root1001110100011_1 = true := by decide +kernel
theorem part_root1001110101000001_0 : K.kLeaf geometry leaf_root1001110101000001 grp_root1001110101000001_0 thr_root1001110101000001_0 = true := by decide +kernel
theorem part_root10011101010110_3 : K.kLeaf geometry leaf_root10011101010110 grp_root10011101010110_3 thr_root10011101010110_3 = true := by decide +kernel
theorem part_root1001110110000100_1 : K.kLeaf geometry leaf_root1001110110000100 grp_root1001110110000100_1 thr_root1001110110000100_1 = true := by decide +kernel
theorem part_root10011101100010000000000_5 : K.kLeaf geometry leaf_root10011101100010000000000 grp_root10011101100010000000000_5 thr_root10011101100010000000000_5 = true := by decide +kernel
theorem part_root10011101100011_2 : K.kLeaf geometry leaf_root10011101100011 grp_root10011101100011_2 thr_root10011101100011_2 = true := by decide +kernel
theorem part_root100111100_4 : K.kLeaf geometry leaf_root100111100 grp_root100111100_4 thr_root100111100_4 = true := by decide +kernel
theorem part_root10000000000001_0 : K.kLeaf geometry leaf_root10000000000001 grp_root10000000000001_0 thr_root10000000000001_0 = true := by decide +kernel
theorem part_root10010101_2 : K.kLeaf geometry leaf_root10010101 grp_root10010101_2 thr_root10010101_2 = true := by decide +kernel
theorem part_root101100000001_0 : K.kLeaf geometry leaf_root101100000001 grp_root101100000001_0 thr_root101100000001_0 = true := by decide +kernel
theorem part_root1001000000000101_0 : K.kLeaf geometry leaf_root1001000000000101 grp_root1001000000000101_0 thr_root1001000000000101_0 = true := by decide +kernel

end
