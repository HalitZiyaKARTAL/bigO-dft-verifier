import Submission.M85

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

-- 36 reference groups, 867 action evaluations
theorem part_root10000000000011_2 : K.kLeaf geometry leaf_root10000000000011 grp_root10000000000011_2 thr_root10000000000011_2 = true := by decide +kernel
theorem part_root10000010_0 : K.kLeaf geometry leaf_root10000010 grp_root10000010_0 thr_root10000010_0 = true := by decide +kernel
theorem part_root100001110_0 : K.kLeaf geometry leaf_root100001110 grp_root100001110_0 thr_root100001110_0 = true := by decide +kernel
theorem part_root100010000000000011_3 : K.kLeaf geometry leaf_root100010000000000011 grp_root100010000000000011_3 thr_root100010000000000011_3 = true := by decide +kernel
theorem part_root100010000010_2 : K.kLeaf geometry leaf_root100010000010 grp_root100010000010_2 thr_root100010000010_2 = true := by decide +kernel
theorem part_root10001000010000000001_0 : K.kLeaf geometry leaf_root10001000010000000001 grp_root10001000010000000001_0 thr_root10001000010000000001_0 = true := by decide +kernel
theorem part_root10001000010001_0 : K.kLeaf geometry leaf_root10001000010001 grp_root10001000010001_0 thr_root10001000010001_0 = true := by decide +kernel
theorem part_root1000100010_2 : K.kLeaf geometry leaf_root1000100010 grp_root1000100010_2 thr_root1000100010_2 = true := by decide +kernel
theorem part_root1000100100001_1 : K.kLeaf geometry leaf_root1000100100001 grp_root1000100100001_1 thr_root1000100100001_1 = true := by decide +kernel
theorem part_root1000100101001_1 : K.kLeaf geometry leaf_root1000100101001 grp_root1000100101001_1 thr_root1000100101001_1 = true := by decide +kernel
theorem part_root100010100_3 : K.kLeaf geometry leaf_root100010100 grp_root100010100_3 thr_root100010100_3 = true := by decide +kernel
theorem part_root100100000000011_1 : K.kLeaf geometry leaf_root100100000000011 grp_root100100000000011_1 thr_root100100000000011_1 = true := by decide +kernel
theorem part_root10010001_2 : K.kLeaf geometry leaf_root10010001 grp_root10010001_2 thr_root10010001_2 = true := by decide +kernel
theorem part_root100100100001_0 : K.kLeaf geometry leaf_root100100100001 grp_root100100100001_0 thr_root100100100001_0 = true := by decide +kernel
theorem part_root1001001001_0 : K.kLeaf geometry leaf_root1001001001 grp_root1001001001_0 thr_root1001001001_0 = true := by decide +kernel
theorem part_root100100110000100_1 : K.kLeaf geometry leaf_root100100110000100 grp_root100100110000100_1 thr_root100100110000100_1 = true := by decide +kernel
theorem part_root100100110010_1 : K.kLeaf geometry leaf_root100100110010 grp_root100100110010_1 thr_root100100110010_1 = true := by decide +kernel
theorem part_root1001001100110000001_0 : K.kLeaf geometry leaf_root1001001100110000001 grp_root1001001100110000001_0 thr_root1001001100110000001_0 = true := by decide +kernel
theorem part_root1001001100111_1 : K.kLeaf geometry leaf_root1001001100111 grp_root1001001100111_1 thr_root1001001100111_1 = true := by decide +kernel
theorem part_root10010011101_0 : K.kLeaf geometry leaf_root10010011101 grp_root10010011101_0 thr_root10010011101_0 = true := by decide +kernel
theorem part_root10010111_1 : K.kLeaf geometry leaf_root10010111 grp_root10010111_1 thr_root10010111_1 = true := by decide +kernel
theorem part_root10011101000000001_2 : K.kLeaf geometry leaf_root10011101000000001 grp_root10011101000000001_2 thr_root10011101000000001_2 = true := by decide +kernel
theorem part_root1001110100000010001_0 : K.kLeaf geometry leaf_root1001110100000010001 grp_root1001110100000010001_0 thr_root1001110100000010001_0 = true := by decide +kernel
theorem part_root100111010000010011_1 : K.kLeaf geometry leaf_root100111010000010011 grp_root100111010000010011_1 thr_root100111010000010011_1 = true := by decide +kernel
theorem part_root10011101000001011_4 : K.kLeaf geometry leaf_root10011101000001011 grp_root10011101000001011_4 thr_root10011101000001011_4 = true := by decide +kernel
theorem part_root1001110100011_4 : K.kLeaf geometry leaf_root1001110100011 grp_root1001110100011_4 thr_root1001110100011_4 = true := by decide +kernel
theorem part_root10011101010001_1 : K.kLeaf geometry leaf_root10011101010001 grp_root10011101010001_1 thr_root10011101010001_1 = true := by decide +kernel
theorem part_root10011101010111_2 : K.kLeaf geometry leaf_root10011101010111 grp_root10011101010111_2 thr_root10011101010111_2 = true := by decide +kernel
theorem part_root1001110110000100_4 : K.kLeaf geometry leaf_root1001110110000100 grp_root1001110110000100_4 thr_root1001110110000100_4 = true := by decide +kernel
theorem part_root10011101100010000000001_2 : K.kLeaf geometry leaf_root10011101100010000000001 grp_root10011101100010000000001_2 thr_root10011101100010000000001_2 = true := by decide +kernel
theorem part_root10011101101_1 : K.kLeaf geometry leaf_root10011101101 grp_root10011101101_1 thr_root10011101101_1 = true := by decide +kernel
theorem part_root10011111_0 : K.kLeaf geometry leaf_root10011111 grp_root10011111_0 thr_root10011111_0 = true := by decide +kernel
theorem part_root10010101_1 : K.kLeaf geometry leaf_root10010101 grp_root10010101_1 thr_root10010101_1 = true := by decide +kernel
theorem part_root10001000000100_1 : K.kLeaf geometry leaf_root10001000000100 grp_root10001000000100_1 thr_root10001000000100_1 = true := by decide +kernel
theorem part_root10001000000000001000_1 : K.kLeaf geometry leaf_root10001000000000001000 grp_root10001000000000001000_1 thr_root10001000000000001000_1 = true := by decide +kernel
theorem part_root100000000010_0 : K.kLeaf geometry leaf_root100000000010 grp_root100000000010_0 thr_root100000000010_0 = true := by decide +kernel

end
