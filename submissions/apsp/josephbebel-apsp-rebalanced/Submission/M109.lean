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

theorem check_root00 : checkDecodedAt geometry node_root00 polygon_root00 = true :=
  leaf_cover geometry leaf_root00 polygon_root00 (grp_root00_0)
    (K.kLeaf_vertices _ _ _ _ part_root00_0)
    (by decide +kernel)
theorem check_root10000000000000 : checkDecodedAt geometry node_root10000000000000 polygon_root10000000000000 = true :=
  leaf_cover geometry leaf_root10000000000000 polygon_root10000000000000 (grp_root10000000000000_0 ++ (grp_root10000000000000_1 ++ (grp_root10000000000000_2 ++ (grp_root10000000000000_3 ++ (grp_root10000000000000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000000000000_3) (K.kLeaf_vertices _ _ _ _ part_root10000000000000_4)))))
    (by decide +kernel)
theorem check_root10000000000001 : checkDecodedAt geometry node_root10000000000001 polygon_root10000000000001 = true :=
  leaf_cover geometry leaf_root10000000000001 polygon_root10000000000001 (grp_root10000000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10000000000001_0)
    (by decide +kernel)
theorem check_root10000000000101 : checkDecodedAt geometry node_root10000000000101 polygon_root10000000000101 = true :=
  leaf_cover geometry leaf_root10000000000101 polygon_root10000000000101 (grp_root10000000000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root10000000000101_0)
    (by decide +kernel)
theorem check_root100000000010 : checkDecodedAt geometry node_root100000000010 polygon_root100000000010 = true :=
  leaf_cover geometry leaf_root100000000010 polygon_root100000000010 (grp_root100000000010_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000000010_0)
    (by decide +kernel)
theorem check_root1000000001111 : checkDecodedAt geometry node_root1000000001111 polygon_root1000000001111 = true :=
  leaf_cover geometry leaf_root1000000001111 polygon_root1000000001111 (grp_root1000000001111_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000000001111_0)
    (by decide +kernel)
theorem check_root1000000010 : checkDecodedAt geometry node_root1000000010 polygon_root1000000010 = true :=
  leaf_cover geometry leaf_root1000000010 polygon_root1000000010 (grp_root1000000010_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000000010_0)
    (by decide +kernel)
theorem check_root100001101 : checkDecodedAt geometry node_root100001101 polygon_root100001101 = true :=
  leaf_cover geometry leaf_root100001101 polygon_root100001101 (grp_root100001101_0 ++ (grp_root100001101_1 ++ (grp_root100001101_2 ++ (grp_root100001101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100001101_2) (K.kLeaf_vertices _ _ _ _ part_root100001101_3))))
    (by decide +kernel)
theorem check_root100001111 : checkDecodedAt geometry node_root100001111 polygon_root100001111 = true :=
  leaf_cover geometry leaf_root100001111 polygon_root100001111 (grp_root100001111_0)
    (K.kLeaf_vertices _ _ _ _ part_root100001111_0)
    (by decide +kernel)
theorem check_root100010000000000001 : checkDecodedAt geometry node_root100010000000000001 polygon_root100010000000000001 = true :=
  leaf_cover geometry leaf_root100010000000000001 polygon_root100010000000000001 (grp_root100010000000000001_0 ++ (grp_root100010000000000001_1 ++ (grp_root100010000000000001_2 ++ (grp_root100010000000000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000001_2) (K.kLeaf_vertices _ _ _ _ part_root100010000000000001_3))))
    (by decide +kernel)
theorem check_root100010000000000011 : checkDecodedAt geometry node_root100010000000000011 polygon_root100010000000000011 = true :=
  leaf_cover geometry leaf_root100010000000000011 polygon_root100010000000000011 (grp_root100010000000000011_0 ++ (grp_root100010000000000011_1 ++ (grp_root100010000000000011_2 ++ (grp_root100010000000000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000011_2) (K.kLeaf_vertices _ _ _ _ part_root100010000000000011_3))))
    (by decide +kernel)
theorem check_root1000100000001 : checkDecodedAt geometry node_root1000100000001 polygon_root1000100000001 = true :=
  leaf_cover geometry leaf_root1000100000001 polygon_root1000100000001 (grp_root1000100000001_0 ++ (grp_root1000100000001_1 ++ (grp_root1000100000001_2 ++ (grp_root1000100000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100000001_2) (K.kLeaf_vertices _ _ _ _ part_root1000100000001_3))))
    (by decide +kernel)
theorem check_root100010000100000000000 : checkDecodedAt geometry node_root100010000100000000000 polygon_root100010000100000000000 = true :=
  leaf_cover geometry leaf_root100010000100000000000 polygon_root100010000100000000000 (grp_root100010000100000000000_0 ++ (grp_root100010000100000000000_1 ++ (grp_root100010000100000000000_2 ++ (grp_root100010000100000000000_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100000000000_2) (K.kLeaf_vertices _ _ _ _ part_root100010000100000000000_3))))
    (by decide +kernel)
theorem check_root1000100001000000000010 : checkDecodedAt geometry node_root1000100001000000000010 polygon_root1000100001000000000010 = true :=
  leaf_cover geometry leaf_root1000100001000000000010 polygon_root1000100001000000000010 (grp_root1000100001000000000010_0 ++ (grp_root1000100001000000000010_1 ++ (grp_root1000100001000000000010_2 ++ (grp_root1000100001000000000010_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001000000000010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001000000000010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001000000000010_2) (K.kLeaf_vertices _ _ _ _ part_root1000100001000000000010_3))))
    (by decide +kernel)
theorem check_root1000100001000000001 : checkDecodedAt geometry node_root1000100001000000001 polygon_root1000100001000000001 = true :=
  leaf_cover geometry leaf_root1000100001000000001 polygon_root1000100001000000001 (grp_root1000100001000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000100001000000001_0)
    (by decide +kernel)
theorem check_root100010000100001 : checkDecodedAt geometry node_root100010000100001 polygon_root100010000100001 = true :=
  leaf_cover geometry leaf_root100010000100001 polygon_root100010000100001 (grp_root100010000100001_0 ++ (grp_root100010000100001_1 ++ (grp_root100010000100001_2 ++ (grp_root100010000100001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000100001_2) (K.kLeaf_vertices _ _ _ _ part_root100010000100001_3))))
    (by decide +kernel)
theorem check_root10001001000001 : checkDecodedAt geometry node_root10001001000001 polygon_root10001001000001 = true :=
  leaf_cover geometry leaf_root10001001000001 polygon_root10001001000001 (grp_root10001001000001_0 ++ (grp_root10001001000001_1 ++ (grp_root10001001000001_2 ++ (grp_root10001001000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001000001_2) (K.kLeaf_vertices _ _ _ _ part_root10001001000001_3))))
    (by decide +kernel)
theorem check_root1000100101000 : checkDecodedAt geometry node_root1000100101000 polygon_root1000100101000 = true :=
  leaf_cover geometry leaf_root1000100101000 polygon_root1000100101000 (grp_root1000100101000_0 ++ (grp_root1000100101000_1 ++ (grp_root1000100101000_2 ++ (grp_root1000100101000_3 ++ (grp_root1000100101000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100101000_3) (K.kLeaf_vertices _ _ _ _ part_root1000100101000_4)))))
    (by decide +kernel)
theorem check_root100010010101 : checkDecodedAt geometry node_root100010010101 polygon_root100010010101 = true :=
  leaf_cover geometry leaf_root100010010101 polygon_root100010010101 (grp_root100010010101_0 ++ (grp_root100010010101_1 ++ (grp_root100010010101_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010010101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010010101_1) (K.kLeaf_vertices _ _ _ _ part_root100010010101_2)))
    (by decide +kernel)
theorem check_root10001100 : checkDecodedAt geometry node_root10001100 polygon_root10001100 = true :=
  leaf_cover geometry leaf_root10001100 polygon_root10001100 (grp_root10001100_0)
    (K.kLeaf_vertices _ _ _ _ part_root10001100_0)
    (by decide +kernel)
theorem check_root1000111 : checkDecodedAt geometry node_root1000111 polygon_root1000111 = true :=
  leaf_cover geometry leaf_root1000111 polygon_root1000111 (grp_root1000111_0)
    (K.kLeaf_vertices _ _ _ _ part_root1000111_0)
    (by decide +kernel)
theorem check_root10010000001 : checkDecodedAt geometry node_root10010000001 polygon_root10010000001 = true :=
  leaf_cover geometry leaf_root10010000001 polygon_root10010000001 (grp_root10010000001_0 ++ (grp_root10010000001_1 ++ (grp_root10010000001_2 ++ (grp_root10010000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010000001_2) (K.kLeaf_vertices _ _ _ _ part_root10010000001_3))))
    (by decide +kernel)
theorem check_root10010010000001 : checkDecodedAt geometry node_root10010010000001 polygon_root10010010000001 = true :=
  leaf_cover geometry leaf_root10010010000001 polygon_root10010010000001 (grp_root10010010000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10010010000001_0)
    (by decide +kernel)
theorem check_root100100100001 : checkDecodedAt geometry node_root100100100001 polygon_root100100100001 = true :=
  leaf_cover geometry leaf_root100100100001 polygon_root100100100001 (grp_root100100100001_0 ++ (grp_root100100100001_1 ++ (grp_root100100100001_2 ++ (grp_root100100100001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100001_2) (K.kLeaf_vertices _ _ _ _ part_root100100100001_3))))
    (by decide +kernel)
theorem check_root1001001000100 : checkDecodedAt geometry node_root1001001000100 polygon_root1001001000100 = true :=
  leaf_cover geometry leaf_root1001001000100 polygon_root1001001000100 (grp_root1001001000100_0 ++ (grp_root1001001000100_1 ++ (grp_root1001001000100_2 ++ (grp_root1001001000100_3 ++ (grp_root1001001000100_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000100_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000100_3) (K.kLeaf_vertices _ _ _ _ part_root1001001000100_4)))))
    (by decide +kernel)
theorem check_root1001001010 : checkDecodedAt geometry node_root1001001010 polygon_root1001001010 = true :=
  leaf_cover geometry leaf_root1001001010 polygon_root1001001010 (grp_root1001001010_0 ++ (grp_root1001001010_1 ++ (grp_root1001001010_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001010_1) (K.kLeaf_vertices _ _ _ _ part_root1001001010_2)))
    (by decide +kernel)
theorem check_root1001001100000 : checkDecodedAt geometry node_root1001001100000 polygon_root1001001100000 = true :=
  leaf_cover geometry leaf_root1001001100000 polygon_root1001001100000 (grp_root1001001100000_0 ++ (grp_root1001001100000_1 ++ (grp_root1001001100000_2 ++ (grp_root1001001100000_3 ++ (grp_root1001001100000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100000_3) (K.kLeaf_vertices _ _ _ _ part_root1001001100000_4)))))
    (by decide +kernel)
theorem check_root100100110010 : checkDecodedAt geometry node_root100100110010 polygon_root100100110010 = true :=
  leaf_cover geometry leaf_root100100110010 polygon_root100100110010 (grp_root100100110010_0 ++ (grp_root100100110010_1 ++ (grp_root100100110010_2 ++ (grp_root100100110010_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110010_2) (K.kLeaf_vertices _ _ _ _ part_root100100110010_3))))
    (by decide +kernel)
theorem check_root10010011001100001 : checkDecodedAt geometry node_root10010011001100001 polygon_root10010011001100001 = true :=
  leaf_cover geometry leaf_root10010011001100001 polygon_root10010011001100001 (grp_root10010011001100001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10010011001100001_0)
    (by decide +kernel)
theorem check_root100100110011001 : checkDecodedAt geometry node_root100100110011001 polygon_root100100110011001 = true :=
  leaf_cover geometry leaf_root100100110011001 polygon_root100100110011001 (grp_root100100110011001_0 ++ (grp_root100100110011001_1 ++ (grp_root100100110011001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011001_1) (K.kLeaf_vertices _ _ _ _ part_root100100110011001_2)))
    (by decide +kernel)
theorem check_root100100111001 : checkDecodedAt geometry node_root100100111001 polygon_root100100111001 = true :=
  leaf_cover geometry leaf_root100100111001 polygon_root100100111001 (grp_root100100111001_0 ++ (grp_root100100111001_1 ++ (grp_root100100111001_2 ++ (grp_root100100111001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100111001_2) (K.kLeaf_vertices _ _ _ _ part_root100100111001_3))))
    (by decide +kernel)
theorem check_root10010101 : checkDecodedAt geometry node_root10010101 polygon_root10010101 = true :=
  leaf_cover geometry leaf_root10010101 polygon_root10010101 (grp_root10010101_0 ++ (grp_root10010101_1 ++ (grp_root10010101_2 ++ (grp_root10010101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010101_2) (K.kLeaf_vertices _ _ _ _ part_root10010101_3))))
    (by decide +kernel)
theorem check_root100101101 : checkDecodedAt geometry node_root100101101 polygon_root100101101 = true :=
  leaf_cover geometry leaf_root100101101 polygon_root100101101 (grp_root100101101_0 ++ (grp_root100101101_1 ++ (grp_root100101101_2 ++ (grp_root100101101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100101101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100101101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100101101_2) (K.kLeaf_vertices _ _ _ _ part_root100101101_3))))
    (by decide +kernel)
theorem check_root10011101000000001 : checkDecodedAt geometry node_root10011101000000001 polygon_root10011101000000001 = true :=
  leaf_cover geometry leaf_root10011101000000001 polygon_root10011101000000001 (grp_root10011101000000001_0 ++ (grp_root10011101000000001_1 ++ (grp_root10011101000000001_2 ++ (grp_root10011101000000001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000001_2) (K.kLeaf_vertices _ _ _ _ part_root10011101000000001_3))))
    (by decide +kernel)
theorem check_root10011101000000101 : checkDecodedAt geometry node_root10011101000000101 polygon_root10011101000000101 = true :=
  leaf_cover geometry leaf_root10011101000000101 polygon_root10011101000000101 (grp_root10011101000000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root10011101000000101_0)
    (by decide +kernel)
theorem check_root1001110100000011 : checkDecodedAt geometry node_root1001110100000011 polygon_root1001110100000011 = true :=
  leaf_cover geometry leaf_root1001110100000011 polygon_root1001110100000011 (grp_root1001110100000011_0 ++ (grp_root1001110100000011_1 ++ (grp_root1001110100000011_2 ++ (grp_root1001110100000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110100000011_2) (K.kLeaf_vertices _ _ _ _ part_root1001110100000011_3))))
    (by decide +kernel)
theorem check_root10011101000001011 : checkDecodedAt geometry node_root10011101000001011 polygon_root10011101000001011 = true :=
  leaf_cover geometry leaf_root10011101000001011 polygon_root10011101000001011 (grp_root10011101000001011_0 ++ (grp_root10011101000001011_1 ++ (grp_root10011101000001011_2 ++ (grp_root10011101000001011_3 ++ (grp_root10011101000001011_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001011_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000001011_3) (K.kLeaf_vertices _ _ _ _ part_root10011101000001011_4)))))
    (by decide +kernel)
theorem check_root10011101000100 : checkDecodedAt geometry node_root10011101000100 polygon_root10011101000100 = true :=
  leaf_cover geometry leaf_root10011101000100 polygon_root10011101000100 (grp_root10011101000100_0 ++ (grp_root10011101000100_1 ++ (grp_root10011101000100_2 ++ (grp_root10011101000100_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000100_2) (K.kLeaf_vertices _ _ _ _ part_root10011101000100_3))))
    (by decide +kernel)
theorem check_root10011101000101 : checkDecodedAt geometry node_root10011101000101 polygon_root10011101000101 = true :=
  leaf_cover geometry leaf_root10011101000101 polygon_root10011101000101 (grp_root10011101000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root10011101000101_0)
    (by decide +kernel)
theorem check_root10011101010001 : checkDecodedAt geometry node_root10011101010001 polygon_root10011101010001 = true :=
  leaf_cover geometry leaf_root10011101010001 polygon_root10011101010001 (grp_root10011101010001_0 ++ (grp_root10011101010001_1 ++ (grp_root10011101010001_2 ++ (grp_root10011101010001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010001_2) (K.kLeaf_vertices _ _ _ _ part_root10011101010001_3))))
    (by decide +kernel)
theorem check_root100111011000000 : checkDecodedAt geometry node_root100111011000000 polygon_root100111011000000 = true :=
  leaf_cover geometry leaf_root100111011000000 polygon_root100111011000000 (grp_root100111011000000_0 ++ (grp_root100111011000000_1 ++ (grp_root100111011000000_2 ++ (grp_root100111011000000_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111011000000_2) (K.kLeaf_vertices _ _ _ _ part_root100111011000000_3))))
    (by decide +kernel)
theorem check_root1001110110000100 : checkDecodedAt geometry node_root1001110110000100 polygon_root1001110110000100 = true :=
  leaf_cover geometry leaf_root1001110110000100 polygon_root1001110110000100 (grp_root1001110110000100_0 ++ (grp_root1001110110000100_1 ++ (grp_root1001110110000100_2 ++ (grp_root1001110110000100_3 ++ (grp_root1001110110000100_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000100_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000100_3) (K.kLeaf_vertices _ _ _ _ part_root1001110110000100_4)))))
    (by decide +kernel)
theorem check_root100111011000100000001 : checkDecodedAt geometry node_root100111011000100000001 polygon_root100111011000100000001 = true :=
  leaf_cover geometry leaf_root100111011000100000001 polygon_root100111011000100000001 (grp_root100111011000100000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100111011000100000001_0)
    (by decide +kernel)
theorem check_root10011101100010001 : checkDecodedAt geometry node_root10011101100010001 polygon_root10011101100010001 = true :=
  leaf_cover geometry leaf_root10011101100010001 polygon_root10011101100010001 (grp_root10011101100010001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10011101100010001_0)
    (by decide +kernel)
theorem check_root100111011000101 : checkDecodedAt geometry node_root100111011000101 polygon_root100111011000101 = true :=
  leaf_cover geometry leaf_root100111011000101 polygon_root100111011000101 (grp_root100111011000101_0)
    (K.kLeaf_vertices _ _ _ _ part_root100111011000101_0)
    (by decide +kernel)
theorem check_root100111101 : checkDecodedAt geometry node_root100111101 polygon_root100111101 = true :=
  leaf_cover geometry leaf_root100111101 polygon_root100111101 (grp_root100111101_0 ++ (grp_root100111101_1))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111101_0) (K.kLeaf_vertices _ _ _ _ part_root100111101_1))
    (by decide +kernel)
theorem check_root101000 : checkDecodedAt geometry node_root101000 polygon_root101000 = true :=
  leaf_cover geometry leaf_root101000 polygon_root101000 (grp_root101000_0)
    (K.kLeaf_vertices _ _ _ _ part_root101000_0)
    (by decide +kernel)
theorem check_root1011000000001 : checkDecodedAt geometry node_root1011000000001 polygon_root1011000000001 = true :=
  leaf_cover geometry leaf_root1011000000001 polygon_root1011000000001 (grp_root1011000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1011000000001_0)
    (by decide +kernel)
theorem check_root1011000001 : checkDecodedAt geometry node_root1011000001 polygon_root1011000001 = true :=
  leaf_cover geometry leaf_root1011000001 polygon_root1011000001 (grp_root1011000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1011000001_0)
    (by decide +kernel)
theorem check_root1011001 : checkDecodedAt geometry node_root1011001 polygon_root1011001 = true :=
  leaf_cover geometry leaf_root1011001 polygon_root1011001 (grp_root1011001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1011001_0)
    (by decide +kernel)
theorem check_root1111 : checkDecodedAt geometry node_root1111 polygon_root1111 = true :=
  leaf_cover geometry leaf_root1111 polygon_root1111 (grp_root1111_0)
    (K.kLeaf_vertices _ _ _ _ part_root1111_0)
    (by decide +kernel)

end
