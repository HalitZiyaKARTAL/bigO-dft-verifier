import Submission.M100
import Submission.M101
import Submission.M102
import Submission.M103
import Submission.M104
import Submission.M105
import Submission.M85
import Submission.M90
import Submission.M91
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M95
import Submission.M96
import Submission.M97
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

set_option maxRecDepth 100000

theorem check_root01 : checkDecodedAt geometry node_root01 polygon_root01 = true :=
  leaf_cover geometry leaf_root01 polygon_root01 (grp_root01_0)
    (K.kLeaf_vertices _ _ _ _ part_root01_0)
    (by decide +kernel)
theorem check_root10000000000011 : checkDecodedAt geometry node_root10000000000011 polygon_root10000000000011 = true :=
  leaf_cover geometry leaf_root10000000000011 polygon_root10000000000011 (grp_root10000000000011_0 ++ (grp_root10000000000011_1 ++ (grp_root10000000000011_2 ++ (grp_root10000000000011_3 ++ (grp_root10000000000011_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000011_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000011_3) (K.kLeaf_vertices _ _ _ _ part_root10000000000011_4)))))
    (by decide +kernel)
theorem check_root10000000000100 : checkDecodedAt geometry node_root10000000000100 polygon_root10000000000100 = true :=
  leaf_cover geometry leaf_root10000000000100 polygon_root10000000000100 (grp_root10000000000100_0)
    (K.kLeaf_vertices _ _ _ _ part_root10000000000100_0)
    (by decide +kernel)
theorem check_root1000000001011 : checkDecodedAt geometry node_root1000000001011 polygon_root1000000001011 = true :=
  leaf_cover geometry leaf_root1000000001011 polygon_root1000000001011 (grp_root1000000001011_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000000001011_0)
    (by decide +kernel)
theorem check_root1000000001110 : checkDecodedAt geometry node_root1000000001110 polygon_root1000000001110 = true :=
  leaf_cover geometry leaf_root1000000001110 polygon_root1000000001110 (grp_root1000000001110_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000000001110_0)
    (by decide +kernel)
theorem check_root100000111 : checkDecodedAt geometry node_root100000111 polygon_root100000111 = true :=
  leaf_cover geometry leaf_root100000111 polygon_root100000111 (grp_root100000111_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000111_0)
    (by decide +kernel)
theorem check_root1000010 : checkDecodedAt geometry node_root1000010 polygon_root1000010 = true :=
  leaf_cover geometry leaf_root1000010 polygon_root1000010 (grp_root1000010_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000010_0)
    (by decide +kernel)
theorem check_root100001100 : checkDecodedAt geometry node_root100001100 polygon_root100001100 = true :=
  leaf_cover geometry leaf_root100001100 polygon_root100001100 (grp_root100001100_0 ++ (grp_root100001100_1 ++ (grp_root100001100_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001100_1) (K.kLeaf_vertices _ _ _ _ part_root100001100_2)))
    (by decide +kernel)
theorem check_root1000100000000000101 : checkDecodedAt geometry node_root1000100000000000101 polygon_root1000100000000000101 = true :=
  leaf_cover geometry leaf_root1000100000000000101 polygon_root1000100000000000101 (grp_root1000100000000000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000100000000000101_0)
    (by decide +kernel)
theorem check_root10001000000001 : checkDecodedAt geometry node_root10001000000001 polygon_root10001000000001 = true :=
  leaf_cover geometry leaf_root10001000000001 polygon_root10001000000001 (grp_root10001000000001_0 ++ (grp_root10001000000001_1 ++ (grp_root10001000000001_2 ++ (grp_root10001000000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000001_2) (K.kLeaf_vertices _ _ _ _ part_root10001000000001_3))))
    (by decide +kernel)
theorem check_root100010000010 : checkDecodedAt geometry node_root100010000010 polygon_root100010000010 = true :=
  leaf_cover geometry leaf_root100010000010 polygon_root100010000010 (grp_root100010000010_0 ++ (grp_root100010000010_1 ++ (grp_root100010000010_2 ++ (grp_root100010000010_3 ++ (grp_root100010000010_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000010_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000010_3) (K.kLeaf_vertices _ _ _ _ part_root100010000010_4)))))
    (by decide +kernel)
theorem check_root100010000011 : checkDecodedAt geometry node_root100010000011 polygon_root100010000011 = true :=
  leaf_cover geometry leaf_root100010000011 polygon_root100010000011 (grp_root100010000011_0 ++ (grp_root100010000011_1 ++ (grp_root100010000011_2 ++ (grp_root100010000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000011_2) (K.kLeaf_vertices _ _ _ _ part_root100010000011_3))))
    (by decide +kernel)
theorem check_root10001000010000000001 : checkDecodedAt geometry node_root10001000010000000001 polygon_root10001000010000000001 = true :=
  leaf_cover geometry leaf_root10001000010000000001 polygon_root10001000010000000001 (grp_root10001000010000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10001000010000000001_0)
    (by decide +kernel)
theorem check_root1000100001000001 : checkDecodedAt geometry node_root1000100001000001 polygon_root1000100001000001 = true :=
  leaf_cover geometry leaf_root1000100001000001 polygon_root1000100001000001 (grp_root1000100001000001_0 ++ (grp_root1000100001000001_1 ++ (grp_root1000100001000001_2 ++ (grp_root1000100001000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001000001_2) (K.kLeaf_vertices _ _ _ _ part_root1000100001000001_3))))
    (by decide +kernel)
theorem check_root100010000101 : checkDecodedAt geometry node_root100010000101 polygon_root100010000101 = true :=
  leaf_cover geometry leaf_root100010000101 polygon_root100010000101 (grp_root100010000101_0 ++ (grp_root100010000101_1 ++ (grp_root100010000101_2 ++ (grp_root100010000101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000101_2) (K.kLeaf_vertices _ _ _ _ part_root100010000101_3))))
    (by decide +kernel)
theorem check_root10001001000000 : checkDecodedAt geometry node_root10001001000000 polygon_root10001001000000 = true :=
  leaf_cover geometry leaf_root10001001000000 polygon_root10001001000000 (grp_root10001001000000_0 ++ (grp_root10001001000000_1 ++ (grp_root10001001000000_2 ++ (grp_root10001001000000_3 ++ (grp_root10001001000000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000000_3) (K.kLeaf_vertices _ _ _ _ part_root10001001000000_4)))))
    (by decide +kernel)
theorem check_root1000100100001 : checkDecodedAt geometry node_root1000100100001 polygon_root1000100100001 = true :=
  leaf_cover geometry leaf_root1000100100001 polygon_root1000100100001 (grp_root1000100100001_0 ++ (grp_root1000100100001_1 ++ (grp_root1000100100001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100100001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100100001_1) (K.kLeaf_vertices _ _ _ _ part_root1000100100001_2)))
    (by decide +kernel)
theorem check_root100010101 : checkDecodedAt geometry node_root100010101 polygon_root100010101 = true :=
  leaf_cover geometry leaf_root100010101 polygon_root100010101 (grp_root100010101_0 ++ (grp_root100010101_1 ++ (grp_root100010101_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010101_1) (K.kLeaf_vertices _ _ _ _ part_root100010101_2)))
    (by decide +kernel)
theorem check_root10001011 : checkDecodedAt geometry node_root10001011 polygon_root10001011 = true :=
  leaf_cover geometry leaf_root10001011 polygon_root10001011 (grp_root10001011_0 ++ (grp_root10001011_1 ++ (grp_root10001011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001011_1) (K.kLeaf_vertices _ _ _ _ part_root10001011_2)))
    (by decide +kernel)
theorem check_root10010000000000 : checkDecodedAt geometry node_root10010000000000 polygon_root10010000000000 = true :=
  leaf_cover geometry leaf_root10010000000000 polygon_root10010000000000 (grp_root10010000000000_0 ++ (grp_root10010000000000_1 ++ (grp_root10010000000000_2 ++ (grp_root10010000000000_3 ++ (grp_root10010000000000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000000000_3) (K.kLeaf_vertices _ _ _ _ part_root10010000000000_4)))))
    (by decide +kernel)
theorem check_root1001000000000101 : checkDecodedAt geometry node_root1001000000000101 polygon_root1001000000000101 = true :=
  leaf_cover geometry leaf_root1001000000000101 polygon_root1001000000000101 (grp_root1001000000000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001000000000101_0)
    (by decide +kernel)
theorem check_root10010001 : checkDecodedAt geometry node_root10010001 polygon_root10010001 = true :=
  leaf_cover geometry leaf_root10010001 polygon_root10010001 (grp_root10010001_0 ++ (grp_root10010001_1 ++ (grp_root10010001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010001_1) (K.kLeaf_vertices _ _ _ _ part_root10010001_2)))
    (by decide +kernel)
theorem check_root100100100000001 : checkDecodedAt geometry node_root100100100000001 polygon_root100100100000001 = true :=
  leaf_cover geometry leaf_root100100100000001 polygon_root100100100000001 (grp_root100100100000001_0 ++ (grp_root100100100000001_1 ++ (grp_root100100100000001_2 ++ (grp_root100100100000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000001_2) (K.kLeaf_vertices _ _ _ _ part_root100100100000001_3))))
    (by decide +kernel)
theorem check_root1001001001 : checkDecodedAt geometry node_root1001001001 polygon_root1001001001 = true :=
  leaf_cover geometry leaf_root1001001001 polygon_root1001001001 (grp_root1001001001_0 ++ (grp_root1001001001_1 ++ (grp_root1001001001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001001_1) (K.kLeaf_vertices _ _ _ _ part_root1001001001_2)))
    (by decide +kernel)
theorem check_root100100110000100 : checkDecodedAt geometry node_root100100110000100 polygon_root100100110000100 = true :=
  leaf_cover geometry leaf_root100100110000100 polygon_root100100110000100 (grp_root100100110000100_0 ++ (grp_root100100110000100_1 ++ (grp_root100100110000100_2 ++ (grp_root100100110000100_3 ++ (grp_root100100110000100_4 ++ (grp_root100100110000100_5))))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000100_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000100_3) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000100_4) (K.kLeaf_vertices _ _ _ _ part_root100100110000100_5))))))
    (by decide +kernel)
theorem check_root10010011000011 : checkDecodedAt geometry node_root10010011000011 polygon_root10010011000011 = true :=
  leaf_cover geometry leaf_root10010011000011 polygon_root10010011000011 (grp_root10010011000011_0 ++ (grp_root10010011000011_1 ++ (grp_root10010011000011_2 ++ (grp_root10010011000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011000011_2) (K.kLeaf_vertices _ _ _ _ part_root10010011000011_3))))
    (by decide +kernel)
theorem check_root1001001100110000001 : checkDecodedAt geometry node_root1001001100110000001 polygon_root1001001100110000001 = true :=
  leaf_cover geometry leaf_root1001001100110000001 polygon_root1001001100110000001 (grp_root1001001100110000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001001100110000001_0)
    (by decide +kernel)
theorem check_root1001001100110001 : checkDecodedAt geometry node_root1001001100110001 polygon_root1001001100110001 = true :=
  leaf_cover geometry leaf_root1001001100110001 polygon_root1001001100110001 (grp_root1001001100110001_0 ++ (grp_root1001001100110001_1 ++ (grp_root1001001100110001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100110001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100110001_1) (K.kLeaf_vertices _ _ _ _ part_root1001001100110001_2)))
    (by decide +kernel)
theorem check_root1001001101 : checkDecodedAt geometry node_root1001001101 polygon_root1001001101 = true :=
  leaf_cover geometry leaf_root1001001101 polygon_root1001001101 (grp_root1001001101_0 ++ (grp_root1001001101_1 ++ (grp_root1001001101_2 ++ (grp_root1001001101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001101_2) (K.kLeaf_vertices _ _ _ _ part_root1001001101_3))))
    (by decide +kernel)
theorem check_root100100111000 : checkDecodedAt geometry node_root100100111000 polygon_root100100111000 = true :=
  leaf_cover geometry leaf_root100100111000 polygon_root100100111000 (grp_root100100111000_0 ++ (grp_root100100111000_1 ++ (grp_root100100111000_2 ++ (grp_root100100111000_3 ++ (grp_root100100111000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111000_3) (K.kLeaf_vertices _ _ _ _ part_root100100111000_4)))))
    (by decide +kernel)
theorem check_root100101100 : checkDecodedAt geometry node_root100101100 polygon_root100101100 = true :=
  leaf_cover geometry leaf_root100101100 polygon_root100101100 (grp_root100101100_0 ++ (grp_root100101100_1 ++ (grp_root100101100_2 ++ (grp_root100101100_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100101100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100101100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100101100_2) (K.kLeaf_vertices _ _ _ _ part_root100101100_3))))
    (by decide +kernel)
theorem check_root1001110001 : checkDecodedAt geometry node_root1001110001 polygon_root1001110001 = true :=
  leaf_cover geometry leaf_root1001110001 polygon_root1001110001 (grp_root1001110001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001110001_0)
    (by decide +kernel)
theorem check_root10011101000000000 : checkDecodedAt geometry node_root10011101000000000 polygon_root10011101000000000 = true :=
  leaf_cover geometry leaf_root10011101000000000 polygon_root10011101000000000 (grp_root10011101000000000_0 ++ (grp_root10011101000000000_1 ++ (grp_root10011101000000000_2 ++ (grp_root10011101000000000_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000000_2) (K.kLeaf_vertices _ _ _ _ part_root10011101000000000_3))))
    (by decide +kernel)
theorem check_root1001110100000010000 : checkDecodedAt geometry node_root1001110100000010000 polygon_root1001110100000010000 = true :=
  leaf_cover geometry leaf_root1001110100000010000 polygon_root1001110100000010000 (grp_root1001110100000010000_0 ++ (grp_root1001110100000010000_1 ++ (grp_root1001110100000010000_2 ++ (grp_root1001110100000010000_3 ++ (grp_root1001110100000010000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000010000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000010000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000010000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000010000_3) (K.kLeaf_vertices _ _ _ _ part_root1001110100000010000_4)))))
    (by decide +kernel)
theorem check_root100111010000001001 : checkDecodedAt geometry node_root100111010000001001 polygon_root100111010000001001 = true :=
  leaf_cover geometry leaf_root100111010000001001 polygon_root100111010000001001 (grp_root100111010000001001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100111010000001001_0)
    (by decide +kernel)
theorem check_root100111010000010011 : checkDecodedAt geometry node_root100111010000010011 polygon_root100111010000010011 = true :=
  leaf_cover geometry leaf_root100111010000010011 polygon_root100111010000010011 (grp_root100111010000010011_0 ++ (grp_root100111010000010011_1 ++ (grp_root100111010000010011_2 ++ (grp_root100111010000010011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010011_2) (K.kLeaf_vertices _ _ _ _ part_root100111010000010011_3))))
    (by decide +kernel)
theorem check_root1001110100001 : checkDecodedAt geometry node_root1001110100001 polygon_root1001110100001 = true :=
  leaf_cover geometry leaf_root1001110100001 polygon_root1001110100001 (grp_root1001110100001_0 ++ (grp_root1001110100001_1 ++ (grp_root1001110100001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100001_1) (K.kLeaf_vertices _ _ _ _ part_root1001110100001_2)))
    (by decide +kernel)
theorem check_root100111010100001 : checkDecodedAt geometry node_root100111010100001 polygon_root100111010100001 = true :=
  leaf_cover geometry leaf_root100111010100001 polygon_root100111010100001 (grp_root100111010100001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100111010100001_0)
    (by decide +kernel)
theorem check_root1001110101010 : checkDecodedAt geometry node_root1001110101010 polygon_root1001110101010 = true :=
  leaf_cover geometry leaf_root1001110101010 polygon_root1001110101010 (grp_root1001110101010_0 ++ (grp_root1001110101010_1 ++ (grp_root1001110101010_2 ++ (grp_root1001110101010_3 ++ (grp_root1001110101010_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110101010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110101010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110101010_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110101010_3) (K.kLeaf_vertices _ _ _ _ part_root1001110101010_4)))))
    (by decide +kernel)
theorem check_root10011101011 : checkDecodedAt geometry node_root10011101011 polygon_root10011101011 = true :=
  leaf_cover geometry leaf_root10011101011 polygon_root10011101011 (grp_root10011101011_0 ++ (grp_root10011101011_1 ++ (grp_root10011101011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101011_1) (K.kLeaf_vertices _ _ _ _ part_root10011101011_2)))
    (by decide +kernel)
theorem check_root100111011000011 : checkDecodedAt geometry node_root100111011000011 polygon_root100111011000011 = true :=
  leaf_cover geometry leaf_root100111011000011 polygon_root100111011000011 (grp_root100111011000011_0 ++ (grp_root100111011000011_1 ++ (grp_root100111011000011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000011_1) (K.kLeaf_vertices _ _ _ _ part_root100111011000011_2)))
    (by decide +kernel)
theorem check_root1001110110001000000001 : checkDecodedAt geometry node_root1001110110001000000001 polygon_root1001110110001000000001 = true :=
  leaf_cover geometry leaf_root1001110110001000000001 polygon_root1001110110001000000001 (grp_root1001110110001000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001110110001000000001_0)
    (by decide +kernel)
theorem check_root100111011000100001 : checkDecodedAt geometry node_root100111011000100001 polygon_root100111011000100001 = true :=
  leaf_cover geometry leaf_root100111011000100001 polygon_root100111011000100001 (grp_root100111011000100001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100111011000100001_0)
    (by decide +kernel)
theorem check_root10011101110 : checkDecodedAt geometry node_root10011101110 polygon_root10011101110 = true :=
  leaf_cover geometry leaf_root10011101110 polygon_root10011101110 (grp_root10011101110_0 ++ (grp_root10011101110_1 ++ (grp_root10011101110_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101110_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101110_1) (K.kLeaf_vertices _ _ _ _ part_root10011101110_2)))
    (by decide +kernel)
theorem check_root10011101111 : checkDecodedAt geometry node_root10011101111 polygon_root10011101111 = true :=
  leaf_cover geometry leaf_root10011101111 polygon_root10011101111 (grp_root10011101111_0 ++ (grp_root10011101111_1 ++ (grp_root10011101111_2 ++ (grp_root10011101111_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101111_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101111_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101111_2) (K.kLeaf_vertices _ _ _ _ part_root10011101111_3))))
    (by decide +kernel)
theorem check_root10101 : checkDecodedAt geometry node_root10101 polygon_root10101 = true :=
  leaf_cover geometry leaf_root10101 polygon_root10101 (grp_root10101_0)
    (K.kLeaf_vertices _ _ _ _ part_root10101_0)
    (by decide +kernel)
theorem check_root1011000000000 : checkDecodedAt geometry node_root1011000000000 polygon_root1011000000000 = true :=
  leaf_cover geometry leaf_root1011000000000 polygon_root1011000000000 (grp_root1011000000000_0 ++ (grp_root1011000000000_1 ++ (grp_root1011000000000_2 ++ (grp_root1011000000000_3 ++ (grp_root1011000000000_4 ++ (grp_root1011000000000_5 ++ (grp_root1011000000000_6)))))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1011000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1011000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1011000000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1011000000000_3) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1011000000000_4) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1011000000000_5) (K.kLeaf_vertices _ _ _ _ part_root1011000000000_6)))))))
    (by decide +kernel)
theorem check_root101100001 : checkDecodedAt geometry node_root101100001 polygon_root101100001 = true :=
  leaf_cover geometry leaf_root101100001 polygon_root101100001 (grp_root101100001_0)
    (K.kLeaf_vertices _ _ _ _ part_root101100001_0)
    (by decide +kernel)
theorem check_root11100 : checkDecodedAt geometry node_root11100 polygon_root11100 = true :=
  leaf_cover geometry leaf_root11100 polygon_root11100 (grp_root11100_0)
    (K.kLeaf_vertices _ _ _ _ part_root11100_0)
    (by decide +kernel)
theorem check_root11101 : checkDecodedAt geometry node_root11101 polygon_root11101 = true :=
  leaf_cover geometry leaf_root11101 polygon_root11101 (grp_root11101_0)
    (K.kLeaf_vertices _ _ _ _ part_root11101_0)
    (by decide +kernel)

end
