import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 867 action evaluations
theorem part_root10000000000011_0 : K.kLeaf geometry leaf_root10000000000011 grp_root10000000000011_0 thr_root10000000000011_0 = true := by decide +kernel
theorem part_root1000000011_0 : K.kLeaf geometry leaf_root1000000011 grp_root1000000011_0 thr_root1000000011_0 = true := by decide +kernel
theorem part_root100001101_2 : K.kLeaf geometry leaf_root100001101 grp_root100001101_2 thr_root100001101_2 = true := by decide +kernel
theorem part_root100010000000000011_1 : K.kLeaf geometry leaf_root100010000000000011 grp_root100010000000000011_1 thr_root100010000000000011_1 = true := by decide +kernel
theorem part_root100010000010_0 : K.kLeaf geometry leaf_root100010000010 grp_root100010000010_0 thr_root100010000010_0 = true := by decide +kernel
theorem part_root1000100001000000000010_3 : K.kLeaf geometry leaf_root1000100001000000000010 grp_root1000100001000000000010_3 thr_root1000100001000000000010_3 = true := by decide +kernel
theorem part_root100010000100001_2 : K.kLeaf geometry leaf_root100010000100001 grp_root100010000100001_2 thr_root100010000100001_2 = true := by decide +kernel
theorem part_root1000100010_0 : K.kLeaf geometry leaf_root1000100010 grp_root1000100010_0 thr_root1000100010_0 = true := by decide +kernel
theorem part_root10001001000001_3 : K.kLeaf geometry leaf_root10001001000001 grp_root10001001000001_3 thr_root10001001000001_3 = true := by decide +kernel
theorem part_root1000100101000_4 : K.kLeaf geometry leaf_root1000100101000 grp_root1000100101000_4 thr_root1000100101000_4 = true := by decide +kernel
theorem part_root100010100_1 : K.kLeaf geometry leaf_root100010100 grp_root100010100_1 thr_root100010100_1 = true := by decide +kernel
theorem part_root1001000000000100_0 : K.kLeaf geometry leaf_root1001000000000100 grp_root1001000000000100_0 thr_root1001000000000100_0 = true := by decide +kernel
theorem part_root10010001_0 : K.kLeaf geometry leaf_root10010001 grp_root10010001_0 thr_root10010001_0 = true := by decide +kernel
theorem part_root1001001000001_1 : K.kLeaf geometry leaf_root1001001000001 grp_root1001001000001_1 thr_root1001001000001_1 = true := by decide +kernel
theorem part_root100100100011_2 : K.kLeaf geometry leaf_root100100100011 grp_root100100100011_2 thr_root100100100011_2 = true := by decide +kernel
theorem part_root1001001100000_4 : K.kLeaf geometry leaf_root1001001100000 grp_root1001001100000_4 thr_root1001001100000_4 = true := by decide +kernel
theorem part_root100100110001_2 : K.kLeaf geometry leaf_root100100110001 grp_root100100110001_2 thr_root100100110001_2 = true := by decide +kernel
theorem part_root100100110011000000011_2 : K.kLeaf geometry leaf_root100100110011000000011 grp_root100100110011000000011_2 thr_root100100110011000000011_2 = true := by decide +kernel
theorem part_root10010011001101_3 : K.kLeaf geometry leaf_root10010011001101 grp_root10010011001101_3 thr_root10010011001101_3 = true := by decide +kernel
theorem part_root100100111001_2 : K.kLeaf geometry leaf_root100100111001 grp_root100100111001_2 thr_root100100111001_2 = true := by decide +kernel
theorem part_root100101101_3 : K.kLeaf geometry leaf_root100101101 grp_root100101101_3 thr_root100101101_3 = true := by decide +kernel
theorem part_root10011101000000001_0 : K.kLeaf geometry leaf_root10011101000000001 grp_root10011101000000001_0 thr_root10011101000000001_0 = true := by decide +kernel
theorem part_root1001110100000010000_3 : K.kLeaf geometry leaf_root1001110100000010000 grp_root1001110100000010000_3 thr_root1001110100000010000_3 = true := by decide +kernel
theorem part_root100111010000010010_3 : K.kLeaf geometry leaf_root100111010000010010 grp_root100111010000010010_3 thr_root100111010000010010_3 = true := by decide +kernel
theorem part_root10011101000001011_2 : K.kLeaf geometry leaf_root10011101000001011 grp_root10011101000001011_2 thr_root10011101000001011_2 = true := by decide +kernel
theorem part_root1001110100011_2 : K.kLeaf geometry leaf_root1001110100011 grp_root1001110100011_2 thr_root1001110100011_2 = true := by decide +kernel
theorem part_root100111010100001_0 : K.kLeaf geometry leaf_root100111010100001 grp_root100111010100001_0 thr_root100111010100001_0 = true := by decide +kernel
theorem part_root10011101010111_0 : K.kLeaf geometry leaf_root10011101010111 grp_root10011101010111_0 thr_root10011101010111_0 = true := by decide +kernel
theorem part_root1001110110000100_2 : K.kLeaf geometry leaf_root1001110110000100 grp_root1001110110000100_2 thr_root1001110110000100_2 = true := by decide +kernel
theorem part_root10011101100010000000001_0 : K.kLeaf geometry leaf_root10011101100010000000001 grp_root10011101100010000000001_0 thr_root10011101100010000000001_0 = true := by decide +kernel
theorem part_root100111011001_0 : K.kLeaf geometry leaf_root100111011001 grp_root100111011001_0 thr_root100111011001_0 = true := by decide +kernel
theorem part_root100111101_0 : K.kLeaf geometry leaf_root100111101 grp_root100111101_0 thr_root100111101_0 = true := by decide +kernel
theorem part_root10010100_0 : K.kLeaf geometry leaf_root10010100 grp_root10010100_0 thr_root10010100_0 = true := by decide +kernel
theorem part_root10010101_3 : K.kLeaf geometry leaf_root10010101 grp_root10010101_3 thr_root10010101_3 = true := by decide +kernel
theorem part_root1011000001_0 : K.kLeaf geometry leaf_root1011000001 grp_root1011000001_0 thr_root1011000001_0 = true := by decide +kernel
theorem part_root00_0 : K.kLeaf geometry leaf_root00 grp_root00_0 thr_root00_0 = true := by decide +kernel

end
