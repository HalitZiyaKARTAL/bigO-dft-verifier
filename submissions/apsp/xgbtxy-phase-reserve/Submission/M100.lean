import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 35 reference groups, 867 action evaluations
theorem part_root100000000000101_1 : K.kLeaf geometry leaf_root100000000000101 grp_root100000000000101_1 thr_root100000000000101_1 = true := by decide +kernel
theorem part_root1000000001011_0 : K.kLeaf geometry leaf_root1000000001011 grp_root1000000001011_0 thr_root1000000001011_0 = true := by decide +kernel
theorem part_root100001100_2 : K.kLeaf geometry leaf_root100001100 grp_root100001100_2 thr_root100001100_2 = true := by decide +kernel
theorem part_root100010000000000001_2 : K.kLeaf geometry leaf_root100010000000000001 grp_root100010000000000001_2 thr_root100010000000000001_2 = true := by decide +kernel
theorem part_root1000100000011_1 : K.kLeaf geometry leaf_root1000100000011 grp_root1000100000011_1 thr_root1000100000011_1 = true := by decide +kernel
theorem part_root1000100001000000000010_0 : K.kLeaf geometry leaf_root1000100001000000000010 grp_root1000100001000000000010_0 thr_root1000100001000000000010_0 = true := by decide +kernel
theorem part_root1000100001000001_3 : K.kLeaf geometry leaf_root1000100001000001 grp_root1000100001000001_3 thr_root1000100001000001_3 = true := by decide +kernel
theorem part_root10001000011_0 : K.kLeaf geometry leaf_root10001000011 grp_root10001000011_0 thr_root10001000011_0 = true := by decide +kernel
theorem part_root10001001000001_0 : K.kLeaf geometry leaf_root10001001000001 grp_root10001001000001_0 thr_root10001001000001_0 = true := by decide +kernel
theorem part_root1000100101000_1 : K.kLeaf geometry leaf_root1000100101000 grp_root1000100101000_1 thr_root1000100101000_1 = true := by decide +kernel
theorem part_root100010011_1 : K.kLeaf geometry leaf_root100010011 grp_root100010011_1 thr_root100010011_1 = true := by decide +kernel
theorem part_root10010000000000_2 : K.kLeaf geometry leaf_root10010000000000 grp_root10010000000000_2 thr_root10010000000000_2 = true := by decide +kernel
theorem part_root1001000001_0 : K.kLeaf geometry leaf_root1001000001 grp_root1001000001_0 thr_root1001000001_0 = true := by decide +kernel
theorem part_root100100100000001_3 : K.kLeaf geometry leaf_root100100100000001 grp_root100100100000001_3 thr_root100100100000001_3 = true := by decide +kernel
theorem part_root1001001000101_2 : K.kLeaf geometry leaf_root1001001000101 grp_root1001001000101_2 thr_root1001001000101_2 = true := by decide +kernel
theorem part_root1001001100000_1 : K.kLeaf geometry leaf_root1001001100000 grp_root1001001100000_1 thr_root1001001100000_1 = true := by decide +kernel
theorem part_root10010011000011_3 : K.kLeaf geometry leaf_root10010011000011 grp_root10010011000011_3 thr_root10010011000011_3 = true := by decide +kernel
theorem part_root100100110011000000010_3 : K.kLeaf geometry leaf_root100100110011000000010 grp_root100100110011000000010_3 thr_root100100110011000000010_3 = true := by decide +kernel
theorem part_root10010011001101_0 : K.kLeaf geometry leaf_root10010011001101 grp_root10010011001101_0 thr_root10010011001101_0 = true := by decide +kernel
theorem part_root100100111000_4 : K.kLeaf geometry leaf_root100100111000 grp_root100100111000_4 thr_root100100111000_4 = true := by decide +kernel
theorem part_root100101101_0 : K.kLeaf geometry leaf_root100101101 grp_root100101101_0 thr_root100101101_0 = true := by decide +kernel
theorem part_root10011101000000000_1 : K.kLeaf geometry leaf_root10011101000000000 grp_root10011101000000000_1 thr_root10011101000000000_1 = true := by decide +kernel
theorem part_root1001110100000010000_0 : K.kLeaf geometry leaf_root1001110100000010000 grp_root1001110100000010000_0 thr_root1001110100000010000_0 = true := by decide +kernel
theorem part_root100111010000010010_0 : K.kLeaf geometry leaf_root100111010000010010 grp_root100111010000010010_0 thr_root100111010000010010_0 = true := by decide +kernel
theorem part_root100111010000010101_2 : K.kLeaf geometry leaf_root100111010000010101 grp_root100111010000010101_2 thr_root100111010000010101_2 = true := by decide +kernel
theorem part_root10011101000101_0 : K.kLeaf geometry leaf_root10011101000101 grp_root10011101000101_0 thr_root10011101000101_0 = true := by decide +kernel
theorem part_root10011101010000001_2 : K.kLeaf geometry leaf_root10011101010000001 grp_root10011101010000001_2 thr_root10011101010000001_2 = true := by decide +kernel
theorem part_root10011101010110_1 : K.kLeaf geometry leaf_root10011101010110 grp_root10011101010110_1 thr_root10011101010110_1 = true := by decide +kernel
theorem part_root100111011000001_3 : K.kLeaf geometry leaf_root100111011000001 grp_root100111011000001_3 thr_root100111011000001_3 = true := by decide +kernel
theorem part_root10011101100010000000000_3 : K.kLeaf geometry leaf_root10011101100010000000000 grp_root10011101100010000000000_3 thr_root10011101100010000000000_3 = true := by decide +kernel
theorem part_root10011101100011_0 : K.kLeaf geometry leaf_root10011101100011 grp_root10011101100011_0 thr_root10011101100011_0 = true := by decide +kernel
theorem part_root100111100_2 : K.kLeaf geometry leaf_root100111100 grp_root100111100_2 thr_root100111100_2 = true := by decide +kernel
theorem part_root10001000000000011_3 : K.kLeaf geometry leaf_root10001000000000011 grp_root10001000000000011_3 thr_root10001000000000011_3 = true := by decide +kernel
theorem part_root1011000000000_3 : K.kLeaf geometry leaf_root1011000000000 grp_root1011000000000_3 thr_root1011000000000_3 = true := by decide +kernel
theorem part_root1011001_0 : K.kLeaf geometry leaf_root1011001 grp_root1011001_0 thr_root1011001_0 = true := by decide +kernel

end
