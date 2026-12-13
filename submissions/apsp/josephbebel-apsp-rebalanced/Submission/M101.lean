import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 868 action evaluations
theorem part_root100000000000101_2 : K.kLeaf geometry leaf_root100000000000101 grp_root100000000000101_2 thr_root100000000000101_2 = true := by decide +kernel
theorem part_root1000000001110_0 : K.kLeaf geometry leaf_root1000000001110 grp_root1000000001110_0 thr_root1000000001110_0 = true := by decide +kernel
theorem part_root100001101_0 : K.kLeaf geometry leaf_root100001101 grp_root100001101_0 thr_root100001101_0 = true := by decide +kernel
theorem part_root100010000000000001_3 : K.kLeaf geometry leaf_root100010000000000001 grp_root100010000000000001_3 thr_root100010000000000001_3 = true := by decide +kernel
theorem part_root1000100000011_2 : K.kLeaf geometry leaf_root1000100000011 grp_root1000100000011_2 thr_root1000100000011_2 = true := by decide +kernel
theorem part_root1000100001000000000010_1 : K.kLeaf geometry leaf_root1000100001000000000010 grp_root1000100001000000000010_1 thr_root1000100001000000000010_1 = true := by decide +kernel
theorem part_root100010000100001_0 : K.kLeaf geometry leaf_root100010000100001 grp_root100010000100001_0 thr_root100010000100001_0 = true := by decide +kernel
theorem part_root10001000011_1 : K.kLeaf geometry leaf_root10001000011 grp_root10001000011_1 thr_root10001000011_1 = true := by decide +kernel
theorem part_root10001001000001_1 : K.kLeaf geometry leaf_root10001001000001 grp_root10001001000001_1 thr_root10001001000001_1 = true := by decide +kernel
theorem part_root1000100101000_2 : K.kLeaf geometry leaf_root1000100101000 grp_root1000100101000_2 thr_root1000100101000_2 = true := by decide +kernel
theorem part_root100010011_2 : K.kLeaf geometry leaf_root100010011 grp_root100010011_2 thr_root100010011_2 = true := by decide +kernel
theorem part_root10010000000000_3 : K.kLeaf geometry leaf_root10010000000000 grp_root10010000000000_3 thr_root10010000000000_3 = true := by decide +kernel
theorem part_root100100001_0 : K.kLeaf geometry leaf_root100100001 grp_root100100001_0 thr_root100100001_0 = true := by decide +kernel
theorem part_root10010010000001_0 : K.kLeaf geometry leaf_root10010010000001 grp_root10010010000001_0 thr_root10010010000001_0 = true := by decide +kernel
theorem part_root100100100011_0 : K.kLeaf geometry leaf_root100100100011 grp_root100100100011_0 thr_root100100100011_0 = true := by decide +kernel
theorem part_root1001001100000_2 : K.kLeaf geometry leaf_root1001001100000 grp_root1001001100000_2 thr_root1001001100000_2 = true := by decide +kernel
theorem part_root100100110001_0 : K.kLeaf geometry leaf_root100100110001 grp_root100100110001_0 thr_root100100110001_0 = true := by decide +kernel
theorem part_root100100110011000000011_0 : K.kLeaf geometry leaf_root100100110011000000011 grp_root100100110011000000011_0 thr_root100100110011000000011_0 = true := by decide +kernel
theorem part_root10010011001101_1 : K.kLeaf geometry leaf_root10010011001101 grp_root10010011001101_1 thr_root10010011001101_1 = true := by decide +kernel
theorem part_root100100111001_0 : K.kLeaf geometry leaf_root100100111001 grp_root100100111001_0 thr_root100100111001_0 = true := by decide +kernel
theorem part_root100101101_1 : K.kLeaf geometry leaf_root100101101 grp_root100101101_1 thr_root100101101_1 = true := by decide +kernel
theorem part_root10011101000000000_2 : K.kLeaf geometry leaf_root10011101000000000 grp_root10011101000000000_2 thr_root10011101000000000_2 = true := by decide +kernel
theorem part_root1001110100000010000_1 : K.kLeaf geometry leaf_root1001110100000010000 grp_root1001110100000010000_1 thr_root1001110100000010000_1 = true := by decide +kernel
theorem part_root100111010000010010_1 : K.kLeaf geometry leaf_root100111010000010010 grp_root100111010000010010_1 thr_root100111010000010010_1 = true := by decide +kernel
theorem part_root10011101000001011_0 : K.kLeaf geometry leaf_root10011101000001011 grp_root10011101000001011_0 thr_root10011101000001011_0 = true := by decide +kernel
theorem part_root1001110100011_0 : K.kLeaf geometry leaf_root1001110100011 grp_root1001110100011_0 thr_root1001110100011_0 = true := by decide +kernel
theorem part_root10011101010000001_3 : K.kLeaf geometry leaf_root10011101010000001 grp_root10011101010000001_3 thr_root10011101010000001_3 = true := by decide +kernel
theorem part_root10011101010110_2 : K.kLeaf geometry leaf_root10011101010110 grp_root10011101010110_2 thr_root10011101010110_2 = true := by decide +kernel
theorem part_root1001110110000100_0 : K.kLeaf geometry leaf_root1001110110000100 grp_root1001110110000100_0 thr_root1001110110000100_0 = true := by decide +kernel
theorem part_root10011101100010000000000_4 : K.kLeaf geometry leaf_root10011101100010000000000 grp_root10011101100010000000000_4 thr_root10011101100010000000000_4 = true := by decide +kernel
theorem part_root10011101100011_1 : K.kLeaf geometry leaf_root10011101100011 grp_root10011101100011_1 thr_root10011101100011_1 = true := by decide +kernel
theorem part_root100111100_3 : K.kLeaf geometry leaf_root100111100 grp_root100111100_3 thr_root100111100_3 = true := by decide +kernel
theorem part_root10001000000101_0 : K.kLeaf geometry leaf_root10001000000101 grp_root10001000000101_0 thr_root10001000000101_0 = true := by decide +kernel
theorem part_root1011000000000_4 : K.kLeaf geometry leaf_root1011000000000 grp_root1011000000000_4 thr_root1011000000000_4 = true := by decide +kernel
theorem part_root1000000001010_0 : K.kLeaf geometry leaf_root1000000001010 grp_root1000000001010_0 thr_root1000000001010_0 = true := by decide +kernel
theorem part_root1000111_0 : K.kLeaf geometry leaf_root1000111 grp_root1000111_0 thr_root1000111_0 = true := by decide +kernel

end
