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

theorem check_root100000000000100 : checkDecodedAt geometry node_root100000000000100 polygon_root100000000000100 = true :=
  leaf_cover geometry leaf_root100000000000100 polygon_root100000000000100 (grp_root100000000000100_0 ++ (grp_root100000000000100_1 ++ (grp_root100000000000100_2 ++ (grp_root100000000000100_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000000100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000000100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000000100_2) (K.kLeaf_vertices _ _ _ _ part_root100000000000100_3))))
    (by decide +kernel)
theorem check_root100000000001100 : checkDecodedAt geometry node_root100000000001100 polygon_root100000000001100 = true :=
  leaf_cover geometry leaf_root100000000001100 polygon_root100000000001100 (grp_root100000000001100_0 ++ (grp_root100000000001100_1 ++ (grp_root100000000001100_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000001100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000001100_1) (K.kLeaf_vertices _ _ _ _ part_root100000000001100_2)))
    (by decide +kernel)
theorem check_root100000000001101 : checkDecodedAt geometry node_root100000000001101 polygon_root100000000001101 = true :=
  leaf_cover geometry leaf_root100000000001101 polygon_root100000000001101 (grp_root100000000001101_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000000001101_0)
    (by decide +kernel)
theorem check_root10000000000111 : checkDecodedAt geometry node_root10000000000111 polygon_root10000000000111 = true :=
  leaf_cover geometry leaf_root10000000000111 polygon_root10000000000111 (grp_root10000000000111_0)
    (K.kLeaf_vertices _ _ _ _ part_root10000000000111_0)
    (by decide +kernel)
theorem check_root100000000100 : checkDecodedAt geometry node_root100000000100 polygon_root100000000100 = true :=
  leaf_cover geometry leaf_root100000000100 polygon_root100000000100 (grp_root100000000100_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000000100_0)
    (by decide +kernel)
theorem check_root1000000001010 : checkDecodedAt geometry node_root1000000001010 polygon_root1000000001010 = true :=
  leaf_cover geometry leaf_root1000000001010 polygon_root1000000001010 (grp_root1000000001010_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000000001010_0)
    (by decide +kernel)
theorem check_root1000000011 : checkDecodedAt geometry node_root1000000011 polygon_root1000000011 = true :=
  leaf_cover geometry leaf_root1000000011 polygon_root1000000011 (grp_root1000000011_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000000011_0)
    (by decide +kernel)
theorem check_root100000010 : checkDecodedAt geometry node_root100000010 polygon_root100000010 = true :=
  leaf_cover geometry leaf_root100000010 polygon_root100000010 (grp_root100000010_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000010_0)
    (by decide +kernel)
theorem check_root100001110 : checkDecodedAt geometry node_root100001110 polygon_root100001110 = true :=
  leaf_cover geometry leaf_root100001110 polygon_root100001110 (grp_root100001110_0 ++ (grp_root100001110_1 ++ (grp_root100001110_2 ++ (grp_root100001110_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001110_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001110_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001110_2) (K.kLeaf_vertices _ _ _ _ part_root100001110_3))))
    (by decide +kernel)
theorem check_root10001000000000001000 : checkDecodedAt geometry node_root10001000000000001000 polygon_root10001000000000001000 = true :=
  leaf_cover geometry leaf_root10001000000000001000 polygon_root10001000000000001000 (grp_root10001000000000001000_0 ++ (grp_root10001000000000001000_1 ++ (grp_root10001000000000001000_2 ++ (grp_root10001000000000001000_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000001000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000001000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000001000_2) (K.kLeaf_vertices _ _ _ _ part_root10001000000000001000_3))))
    (by decide +kernel)
theorem check_root10001000000000001001 : checkDecodedAt geometry node_root10001000000000001001 polygon_root10001000000000001001 = true :=
  leaf_cover geometry leaf_root10001000000000001001 polygon_root10001000000000001001 (grp_root10001000000000001001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10001000000000001001_0)
    (by decide +kernel)
theorem check_root10001000000000010 : checkDecodedAt geometry node_root10001000000000010 polygon_root10001000000000010 = true :=
  leaf_cover geometry leaf_root10001000000000010 polygon_root10001000000000010 (grp_root10001000000000010_0 ++ (grp_root10001000000000010_1 ++ (grp_root10001000000000010_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000010_1) (K.kLeaf_vertices _ _ _ _ part_root10001000000000010_2)))
    (by decide +kernel)
theorem check_root10001000000101 : checkDecodedAt geometry node_root10001000000101 polygon_root10001000000101 = true :=
  leaf_cover geometry leaf_root10001000000101 polygon_root10001000000101 (grp_root10001000000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root10001000000101_0)
    (by decide +kernel)
theorem check_root1000100001000000000011 : checkDecodedAt geometry node_root1000100001000000000011 polygon_root1000100001000000000011 = true :=
  leaf_cover geometry leaf_root1000100001000000000011 polygon_root1000100001000000000011 (grp_root1000100001000000000011_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000100001000000000011_0)
    (by decide +kernel)
theorem check_root100010000100000001 : checkDecodedAt geometry node_root100010000100000001 polygon_root100010000100000001 = true :=
  leaf_cover geometry leaf_root100010000100000001 polygon_root100010000100000001 (grp_root100010000100000001_0 ++ (grp_root100010000100000001_1 ++ (grp_root100010000100000001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100000001_1) (K.kLeaf_vertices _ _ _ _ part_root100010000100000001_2)))
    (by decide +kernel)
theorem check_root10001000010001 : checkDecodedAt geometry node_root10001000010001 polygon_root10001000010001 = true :=
  leaf_cover geometry leaf_root10001000010001 polygon_root10001000010001 (grp_root10001000010001_0 ++ (grp_root10001000010001_1 ++ (grp_root10001000010001_2 ++ (grp_root10001000010001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000010001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000010001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000010001_2) (K.kLeaf_vertices _ _ _ _ part_root10001000010001_3))))
    (by decide +kernel)
theorem check_root10001000011 : checkDecodedAt geometry node_root10001000011 polygon_root10001000011 = true :=
  leaf_cover geometry leaf_root10001000011 polygon_root10001000011 (grp_root10001000011_0 ++ (grp_root10001000011_1 ++ (grp_root10001000011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000011_1) (K.kLeaf_vertices _ _ _ _ part_root10001000011_2)))
    (by decide +kernel)
theorem check_root100010010001 : checkDecodedAt geometry node_root100010010001 polygon_root100010010001 = true :=
  leaf_cover geometry leaf_root100010010001 polygon_root100010010001 (grp_root100010010001_0 ++ (grp_root100010010001_1 ++ (grp_root100010010001_2 ++ (grp_root100010010001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010010001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010010001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010010001_2) (K.kLeaf_vertices _ _ _ _ part_root100010010001_3))))
    (by decide +kernel)
theorem check_root1000100101001 : checkDecodedAt geometry node_root1000100101001 polygon_root1000100101001 = true :=
  leaf_cover geometry leaf_root1000100101001 polygon_root1000100101001 (grp_root1000100101001_0 ++ (grp_root1000100101001_1 ++ (grp_root1000100101001_2 ++ (grp_root1000100101001_3 ++ (grp_root1000100101001_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101001_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101001_3) (K.kLeaf_vertices _ _ _ _ part_root1000100101001_4)))))
    (by decide +kernel)
theorem check_root10001001011 : checkDecodedAt geometry node_root10001001011 polygon_root10001001011 = true :=
  leaf_cover geometry leaf_root10001001011 polygon_root10001001011 (grp_root10001001011_0 ++ (grp_root10001001011_1 ++ (grp_root10001001011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001011_1) (K.kLeaf_vertices _ _ _ _ part_root10001001011_2)))
    (by decide +kernel)
theorem check_root10001101 : checkDecodedAt geometry node_root10001101 polygon_root10001101 = true :=
  leaf_cover geometry leaf_root10001101 polygon_root10001101 (grp_root10001101_0)
    (K.kLeaf_vertices _ _ _ _ part_root10001101_0)
    (by decide +kernel)
theorem check_root1001000000001 : checkDecodedAt geometry node_root1001000000001 polygon_root1001000000001 = true :=
  leaf_cover geometry leaf_root1001000000001 polygon_root1001000000001 (grp_root1001000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001000000001_0)
    (by decide +kernel)
theorem check_root1001000001 : checkDecodedAt geometry node_root1001000001 polygon_root1001000001 = true :=
  leaf_cover geometry leaf_root1001000001 polygon_root1001000001 (grp_root1001000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001000001_0)
    (by decide +kernel)
theorem check_root1001001000001 : checkDecodedAt geometry node_root1001001000001 polygon_root1001001000001 = true :=
  leaf_cover geometry leaf_root1001001000001 polygon_root1001001000001 (grp_root1001001000001_0 ++ (grp_root1001001000001_1 ++ (grp_root1001001000001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000001_1) (K.kLeaf_vertices _ _ _ _ part_root1001001000001_2)))
    (by decide +kernel)
theorem check_root100100100011 : checkDecodedAt geometry node_root100100100011 polygon_root100100100011 = true :=
  leaf_cover geometry leaf_root100100100011 polygon_root100100100011 (grp_root100100100011_0 ++ (grp_root100100100011_1 ++ (grp_root100100100011_2 ++ (grp_root100100100011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100011_2) (K.kLeaf_vertices _ _ _ _ part_root100100100011_3))))
    (by decide +kernel)
theorem check_root100100110000101 : checkDecodedAt geometry node_root100100110000101 polygon_root100100110000101 = true :=
  leaf_cover geometry leaf_root100100110000101 polygon_root100100110000101 (grp_root100100110000101_0 ++ (grp_root100100110000101_1 ++ (grp_root100100110000101_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110000101_1) (K.kLeaf_vertices _ _ _ _ part_root100100110000101_2)))
    (by decide +kernel)
theorem check_root10010011001100000000 : checkDecodedAt geometry node_root10010011001100000000 polygon_root10010011001100000000 = true :=
  leaf_cover geometry leaf_root10010011001100000000 polygon_root10010011001100000000 (grp_root10010011001100000000_0 ++ (grp_root10010011001100000000_1 ++ (grp_root10010011001100000000_2 ++ (grp_root10010011001100000000_3 ++ (grp_root10010011001100000000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001100000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001100000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001100000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001100000000_3) (K.kLeaf_vertices _ _ _ _ part_root10010011001100000000_4)))))
    (by decide +kernel)
theorem check_root100100110011000000010 : checkDecodedAt geometry node_root100100110011000000010 polygon_root100100110011000000010 = true :=
  leaf_cover geometry leaf_root100100110011000000010 polygon_root100100110011000000010 (grp_root100100110011000000010_0 ++ (grp_root100100110011000000010_1 ++ (grp_root100100110011000000010_2 ++ (grp_root100100110011000000010_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000000010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000000010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000000010_2) (K.kLeaf_vertices _ _ _ _ part_root100100110011000000010_3))))
    (by decide +kernel)
theorem check_root10010011001101 : checkDecodedAt geometry node_root10010011001101 polygon_root10010011001101 = true :=
  leaf_cover geometry leaf_root10010011001101 polygon_root10010011001101 (grp_root10010011001101_0 ++ (grp_root10010011001101_1 ++ (grp_root10010011001101_2 ++ (grp_root10010011001101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011001101_2) (K.kLeaf_vertices _ _ _ _ part_root10010011001101_3))))
    (by decide +kernel)
theorem check_root10010011101 : checkDecodedAt geometry node_root10010011101 polygon_root10010011101 = true :=
  leaf_cover geometry leaf_root10010011101 polygon_root10010011101 (grp_root10010011101_0 ++ (grp_root10010011101_1 ++ (grp_root10010011101_2 ++ (grp_root10010011101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010011101_2) (K.kLeaf_vertices _ _ _ _ part_root10010011101_3))))
    (by decide +kernel)
theorem check_root1001001111 : checkDecodedAt geometry node_root1001001111 polygon_root1001001111 = true :=
  leaf_cover geometry leaf_root1001001111 polygon_root1001001111 (grp_root1001001111_0 ++ (grp_root1001001111_1 ++ (grp_root1001001111_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001111_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001111_1) (K.kLeaf_vertices _ _ _ _ part_root1001001111_2)))
    (by decide +kernel)
theorem check_root100110 : checkDecodedAt geometry node_root100110 polygon_root100110 = true :=
  leaf_cover geometry leaf_root100110 polygon_root100110 (grp_root100110_0)
    (K.kLeaf_vertices _ _ _ _ part_root100110_0)
    (by decide +kernel)
theorem check_root1001110000 : checkDecodedAt geometry node_root1001110000 polygon_root1001110000 = true :=
  leaf_cover geometry leaf_root1001110000 polygon_root1001110000 (grp_root1001110000_0 ++ (grp_root1001110000_1 ++ (grp_root1001110000_2 ++ (grp_root1001110000_3 ++ (grp_root1001110000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110000_3) (K.kLeaf_vertices _ _ _ _ part_root1001110000_4)))))
    (by decide +kernel)
theorem check_root10011101000000011 : checkDecodedAt geometry node_root10011101000000011 polygon_root10011101000000011 = true :=
  leaf_cover geometry leaf_root10011101000000011 polygon_root10011101000000011 (grp_root10011101000000011_0 ++ (grp_root10011101000000011_1 ++ (grp_root10011101000000011_2 ++ (grp_root10011101000000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000011_2) (K.kLeaf_vertices _ _ _ _ part_root10011101000000011_3))))
    (by decide +kernel)
theorem check_root10011101000001000 : checkDecodedAt geometry node_root10011101000001000 polygon_root10011101000001000 = true :=
  leaf_cover geometry leaf_root10011101000001000 polygon_root10011101000001000 (grp_root10011101000001000_0 ++ (grp_root10011101000001000_1 ++ (grp_root10011101000001000_2 ++ (grp_root10011101000001000_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001000_2) (K.kLeaf_vertices _ _ _ _ part_root10011101000001000_3))))
    (by decide +kernel)
theorem check_root100111010000010100 : checkDecodedAt geometry node_root100111010000010100 polygon_root100111010000010100 = true :=
  leaf_cover geometry leaf_root100111010000010100 polygon_root100111010000010100 (grp_root100111010000010100_0 ++ (grp_root100111010000010100_1 ++ (grp_root100111010000010100_2 ++ (grp_root100111010000010100_3 ++ (grp_root100111010000010100_4 ++ (grp_root100111010000010100_5))))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010100_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010100_3) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010100_4) (K.kLeaf_vertices _ _ _ _ part_root100111010000010100_5))))))
    (by decide +kernel)
theorem check_root100111010000010101 : checkDecodedAt geometry node_root100111010000010101 polygon_root100111010000010101 = true :=
  leaf_cover geometry leaf_root100111010000010101 polygon_root100111010000010101 (grp_root100111010000010101_0 ++ (grp_root100111010000010101_1 ++ (grp_root100111010000010101_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010101_1) (K.kLeaf_vertices _ _ _ _ part_root100111010000010101_2)))
    (by decide +kernel)
theorem check_root1001110100011 : checkDecodedAt geometry node_root1001110100011 polygon_root1001110100011 = true :=
  leaf_cover geometry leaf_root1001110100011 polygon_root1001110100011 (grp_root1001110100011_0 ++ (grp_root1001110100011_1 ++ (grp_root1001110100011_2 ++ (grp_root1001110100011_3 ++ (grp_root1001110100011_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100011_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100011_3) (K.kLeaf_vertices _ _ _ _ part_root1001110100011_4)))))
    (by decide +kernel)
theorem check_root10011101001 : checkDecodedAt geometry node_root10011101001 polygon_root10011101001 = true :=
  leaf_cover geometry leaf_root10011101001 polygon_root10011101001 (grp_root10011101001_0 ++ (grp_root10011101001_1 ++ (grp_root10011101001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101001_1) (K.kLeaf_vertices _ _ _ _ part_root10011101001_2)))
    (by decide +kernel)
theorem check_root10011101010000001 : checkDecodedAt geometry node_root10011101010000001 polygon_root10011101010000001 = true :=
  leaf_cover geometry leaf_root10011101010000001 polygon_root10011101010000001 (grp_root10011101010000001_0 ++ (grp_root10011101010000001_1 ++ (grp_root10011101010000001_2 ++ (grp_root10011101010000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000001_2) (K.kLeaf_vertices _ _ _ _ part_root10011101010000001_3))))
    (by decide +kernel)
theorem check_root1001110101001 : checkDecodedAt geometry node_root1001110101001 polygon_root1001110101001 = true :=
  leaf_cover geometry leaf_root1001110101001 polygon_root1001110101001 (grp_root1001110101001_0 ++ (grp_root1001110101001_1))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110101001_0) (K.kLeaf_vertices _ _ _ _ part_root1001110101001_1))
    (by decide +kernel)
theorem check_root100111011000001 : checkDecodedAt geometry node_root100111011000001 polygon_root100111011000001 = true :=
  leaf_cover geometry leaf_root100111011000001 polygon_root100111011000001 (grp_root100111011000001_0 ++ (grp_root100111011000001_1 ++ (grp_root100111011000001_2 ++ (grp_root100111011000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000001_2) (K.kLeaf_vertices _ _ _ _ part_root100111011000001_3))))
    (by decide +kernel)
theorem check_root10011101100010000000001 : checkDecodedAt geometry node_root10011101100010000000001 polygon_root10011101100010000000001 = true :=
  leaf_cover geometry leaf_root10011101100010000000001 polygon_root10011101100010000000001 (grp_root10011101100010000000001_0 ++ (grp_root10011101100010000000001_1 ++ (grp_root10011101100010000000001_2 ++ (grp_root10011101100010000000001_3 ++ (grp_root10011101100010000000001_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000001_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000001_3) (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000001_4)))))
    (by decide +kernel)
theorem check_root10011101100010000001 : checkDecodedAt geometry node_root10011101100010000001 polygon_root10011101100010000001 = true :=
  leaf_cover geometry leaf_root10011101100010000001 polygon_root10011101100010000001 (grp_root10011101100010000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10011101100010000001_0)
    (by decide +kernel)
theorem check_root1001110110001001 : checkDecodedAt geometry node_root1001110110001001 polygon_root1001110110001001 = true :=
  leaf_cover geometry leaf_root1001110110001001 polygon_root1001110110001001 (grp_root1001110110001001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001110110001001_0)
    (by decide +kernel)
theorem check_root10011101100011 : checkDecodedAt geometry node_root10011101100011 polygon_root10011101100011 = true :=
  leaf_cover geometry leaf_root10011101100011 polygon_root10011101100011 (grp_root10011101100011_0 ++ (grp_root10011101100011_1 ++ (grp_root10011101100011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100011_1) (K.kLeaf_vertices _ _ _ _ part_root10011101100011_2)))
    (by decide +kernel)
theorem check_root10011111 : checkDecodedAt geometry node_root10011111 polygon_root10011111 = true :=
  leaf_cover geometry leaf_root10011111 polygon_root10011111 (grp_root10011111_0 ++ (grp_root10011111_1 ++ (grp_root10011111_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011111_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011111_1) (K.kLeaf_vertices _ _ _ _ part_root10011111_2)))
    (by decide +kernel)
theorem check_root101100000001 : checkDecodedAt geometry node_root101100000001 polygon_root101100000001 = true :=
  leaf_cover geometry leaf_root101100000001 polygon_root101100000001 (grp_root101100000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root101100000001_0)
    (by decide +kernel)
theorem check_root10110001 : checkDecodedAt geometry node_root10110001 polygon_root10110001 = true :=
  leaf_cover geometry leaf_root10110001 polygon_root10110001 (grp_root10110001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10110001_0)
    (by decide +kernel)
theorem check_root101101 : checkDecodedAt geometry node_root101101 polygon_root101101 = true :=
  leaf_cover geometry leaf_root101101 polygon_root101101 (grp_root101101_0)
    (K.kLeaf_vertices _ _ _ _ part_root101101_0)
    (by decide +kernel)

end
