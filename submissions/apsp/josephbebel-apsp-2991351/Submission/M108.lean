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

theorem check_root100000000000101 : checkDecodedAt geometry node_root100000000000101 polygon_root100000000000101 = true :=
  leaf_cover geometry leaf_root100000000000101 polygon_root100000000000101 (grp_root100000000000101_0 ++ (grp_root100000000000101_1 ++ (grp_root100000000000101_2 ++ (grp_root100000000000101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000000101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000000101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000000000101_2) (K.kLeaf_vertices _ _ _ _ part_root100000000000101_3))))
    (by decide +kernel)
theorem check_root100000000011 : checkDecodedAt geometry node_root100000000011 polygon_root100000000011 = true :=
  leaf_cover geometry leaf_root100000000011 polygon_root100000000011 (grp_root100000000011_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000000011_0)
    (by decide +kernel)
theorem check_root100000000110 : checkDecodedAt geometry node_root100000000110 polygon_root100000000110 = true :=
  leaf_cover geometry leaf_root100000000110 polygon_root100000000110 (grp_root100000000110_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000000110_0)
    (by decide +kernel)
theorem check_root100000011 : checkDecodedAt geometry node_root100000011 polygon_root100000011 = true :=
  leaf_cover geometry leaf_root100000011 polygon_root100000011 (grp_root100000011_0)
    (K.kLeaf_vertices _ _ _ _ part_root100000011_0)
    (by decide +kernel)
theorem check_root10000010 : checkDecodedAt geometry node_root10000010 polygon_root10000010 = true :=
  leaf_cover geometry leaf_root10000010 polygon_root10000010 (grp_root10000010_0 ++ (grp_root10000010_1 ++ (grp_root10000010_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10000010_1) (K.kLeaf_vertices _ _ _ _ part_root10000010_2)))
    (by decide +kernel)
theorem check_root100000110 : checkDecodedAt geometry node_root100000110 polygon_root100000110 = true :=
  leaf_cover geometry leaf_root100000110 polygon_root100000110 (grp_root100000110_0 ++ (grp_root100000110_1 ++ (grp_root100000110_2 ++ (grp_root100000110_3 ++ (grp_root100000110_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000110_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000110_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000110_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100000110_3) (K.kLeaf_vertices _ _ _ _ part_root100000110_4)))))
    (by decide +kernel)
theorem check_root100010000000000000 : checkDecodedAt geometry node_root100010000000000000 polygon_root100010000000000000 = true :=
  leaf_cover geometry leaf_root100010000000000000 polygon_root100010000000000000 (grp_root100010000000000000_0 ++ (grp_root100010000000000000_1 ++ (grp_root100010000000000000_2 ++ (grp_root100010000000000000_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010000000000000_2) (K.kLeaf_vertices _ _ _ _ part_root100010000000000000_3))))
    (by decide +kernel)
theorem check_root10001000000000011 : checkDecodedAt geometry node_root10001000000000011 polygon_root10001000000000011 = true :=
  leaf_cover geometry leaf_root10001000000000011 polygon_root10001000000000011 (grp_root10001000000000011_0 ++ (grp_root10001000000000011_1 ++ (grp_root10001000000000011_2 ++ (grp_root10001000000000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000000011_2) (K.kLeaf_vertices _ _ _ _ part_root10001000000000011_3))))
    (by decide +kernel)
theorem check_root100010000000001 : checkDecodedAt geometry node_root100010000000001 polygon_root100010000000001 = true :=
  leaf_cover geometry leaf_root100010000000001 polygon_root100010000000001 (grp_root100010000000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100010000000001_0)
    (by decide +kernel)
theorem check_root10001000000100 : checkDecodedAt geometry node_root10001000000100 polygon_root10001000000100 = true :=
  leaf_cover geometry leaf_root10001000000100 polygon_root10001000000100 (grp_root10001000000100_0 ++ (grp_root10001000000100_1 ++ (grp_root10001000000100_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000000100_1) (K.kLeaf_vertices _ _ _ _ part_root10001000000100_2)))
    (by decide +kernel)
theorem check_root1000100000011 : checkDecodedAt geometry node_root1000100000011 polygon_root1000100000011 = true :=
  leaf_cover geometry leaf_root1000100000011 polygon_root1000100000011 (grp_root1000100000011_0 ++ (grp_root1000100000011_1 ++ (grp_root1000100000011_2 ++ (grp_root1000100000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100000011_2) (K.kLeaf_vertices _ _ _ _ part_root1000100000011_3))))
    (by decide +kernel)
theorem check_root10001000010000001 : checkDecodedAt geometry node_root10001000010000001 polygon_root10001000010000001 = true :=
  leaf_cover geometry leaf_root10001000010000001 polygon_root10001000010000001 (grp_root10001000010000001_0 ++ (grp_root10001000010000001_1 ++ (grp_root10001000010000001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000010000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001000010000001_1) (K.kLeaf_vertices _ _ _ _ part_root10001000010000001_2)))
    (by decide +kernel)
theorem check_root1000100001001 : checkDecodedAt geometry node_root1000100001001 polygon_root1000100001001 = true :=
  leaf_cover geometry leaf_root1000100001001 polygon_root1000100001001 (grp_root1000100001001_0 ++ (grp_root1000100001001_1 ++ (grp_root1000100001001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100001001_1) (K.kLeaf_vertices _ _ _ _ part_root1000100001001_2)))
    (by decide +kernel)
theorem check_root1000100010 : checkDecodedAt geometry node_root1000100010 polygon_root1000100010 = true :=
  leaf_cover geometry leaf_root1000100010 polygon_root1000100010 (grp_root1000100010_0 ++ (grp_root1000100010_1 ++ (grp_root1000100010_2 ++ (grp_root1000100010_3 ++ (grp_root1000100010_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100010_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100010_3) (K.kLeaf_vertices _ _ _ _ part_root1000100010_4)))))
    (by decide +kernel)
theorem check_root1000100011 : checkDecodedAt geometry node_root1000100011 polygon_root1000100011 = true :=
  leaf_cover geometry leaf_root1000100011 polygon_root1000100011 (grp_root1000100011_0 ++ (grp_root1000100011_1 ++ (grp_root1000100011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1000100011_1) (K.kLeaf_vertices _ _ _ _ part_root1000100011_2)))
    (by decide +kernel)
theorem check_root10001001001 : checkDecodedAt geometry node_root10001001001 polygon_root10001001001 = true :=
  leaf_cover geometry leaf_root10001001001 polygon_root10001001001 (grp_root10001001001_0 ++ (grp_root10001001001_1 ++ (grp_root10001001001_2 ++ (grp_root10001001001_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001001_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10001001001_2) (K.kLeaf_vertices _ _ _ _ part_root10001001001_3))))
    (by decide +kernel)
theorem check_root100010011 : checkDecodedAt geometry node_root100010011 polygon_root100010011 = true :=
  leaf_cover geometry leaf_root100010011 polygon_root100010011 (grp_root100010011_0 ++ (grp_root100010011_1 ++ (grp_root100010011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010011_1) (K.kLeaf_vertices _ _ _ _ part_root100010011_2)))
    (by decide +kernel)
theorem check_root100010100 : checkDecodedAt geometry node_root100010100 polygon_root100010100 = true :=
  leaf_cover geometry leaf_root100010100 polygon_root100010100 (grp_root100010100_0 ++ (grp_root100010100_1 ++ (grp_root100010100_2 ++ (grp_root100010100_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100010100_2) (K.kLeaf_vertices _ _ _ _ part_root100010100_3))))
    (by decide +kernel)
theorem check_root1001000000000100 : checkDecodedAt geometry node_root1001000000000100 polygon_root1001000000000100 = true :=
  leaf_cover geometry leaf_root1001000000000100 polygon_root1001000000000100 (grp_root1001000000000100_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001000000000100_0)
    (by decide +kernel)
theorem check_root100100000000011 : checkDecodedAt geometry node_root100100000000011 polygon_root100100000000011 = true :=
  leaf_cover geometry leaf_root100100000000011 polygon_root100100000000011 (grp_root100100000000011_0 ++ (grp_root100100000000011_1 ++ (grp_root100100000000011_2 ++ (grp_root100100000000011_3 ++ (grp_root100100000000011_4 ++ (grp_root100100000000011_5))))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100000000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100000000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100000000011_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100000000011_3) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100000000011_4) (K.kLeaf_vertices _ _ _ _ part_root100100000000011_5))))))
    (by decide +kernel)
theorem check_root100100000001 : checkDecodedAt geometry node_root100100000001 polygon_root100100000001 = true :=
  leaf_cover geometry leaf_root100100000001 polygon_root100100000001 (grp_root100100000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100100000001_0)
    (by decide +kernel)
theorem check_root100100001 : checkDecodedAt geometry node_root100100001 polygon_root100100001 = true :=
  leaf_cover geometry leaf_root100100001 polygon_root100100001 (grp_root100100001_0 ++ (grp_root100100001_1))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100001_0) (K.kLeaf_vertices _ _ _ _ part_root100100001_1))
    (by decide +kernel)
theorem check_root100100100000000 : checkDecodedAt geometry node_root100100100000000 polygon_root100100100000000 = true :=
  leaf_cover geometry leaf_root100100100000000 polygon_root100100100000000 (grp_root100100100000000_0 ++ (grp_root100100100000000_1 ++ (grp_root100100100000000_2 ++ (grp_root100100100000000_3 ++ (grp_root100100100000000_4 ++ (grp_root100100100000000_5 ++ (grp_root100100100000000_6)))))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000000_3) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000000_4) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100100000000_5) (K.kLeaf_vertices _ _ _ _ part_root100100100000000_6)))))))
    (by decide +kernel)
theorem check_root1001001000101 : checkDecodedAt geometry node_root1001001000101 polygon_root1001001000101 = true :=
  leaf_cover geometry leaf_root1001001000101 polygon_root1001001000101 (grp_root1001001000101_0 ++ (grp_root1001001000101_1 ++ (grp_root1001001000101_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001000101_1) (K.kLeaf_vertices _ _ _ _ part_root1001001000101_2)))
    (by decide +kernel)
theorem check_root1001001011 : checkDecodedAt geometry node_root1001001011 polygon_root1001001011 = true :=
  leaf_cover geometry leaf_root1001001011 polygon_root1001001011 (grp_root1001001011_0 ++ (grp_root1001001011_1 ++ (grp_root1001001011_2 ++ (grp_root1001001011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001011_2) (K.kLeaf_vertices _ _ _ _ part_root1001001011_3))))
    (by decide +kernel)
theorem check_root100100110001 : checkDecodedAt geometry node_root100100110001 polygon_root100100110001 = true :=
  leaf_cover geometry leaf_root100100110001 polygon_root100100110001 (grp_root100100110001_0 ++ (grp_root100100110001_1 ++ (grp_root100100110001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110001_1) (K.kLeaf_vertices _ _ _ _ part_root100100110001_2)))
    (by decide +kernel)
theorem check_root100100110011000000011 : checkDecodedAt geometry node_root100100110011000000011 polygon_root100100110011000000011 = true :=
  leaf_cover geometry leaf_root100100110011000000011 polygon_root100100110011000000011 (grp_root100100110011000000011_0 ++ (grp_root100100110011000000011_1 ++ (grp_root100100110011000000011_2 ++ (grp_root100100110011000000011_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000000011_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000000011_2) (K.kLeaf_vertices _ _ _ _ part_root100100110011000000011_3))))
    (by decide +kernel)
theorem check_root100100110011000001 : checkDecodedAt geometry node_root100100110011000001 polygon_root100100110011000001 = true :=
  leaf_cover geometry leaf_root100100110011000001 polygon_root100100110011000001 (grp_root100100110011000001_0 ++ (grp_root100100110011000001_1 ++ (grp_root100100110011000001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100100110011000001_1) (K.kLeaf_vertices _ _ _ _ part_root100100110011000001_2)))
    (by decide +kernel)
theorem check_root1001001100111 : checkDecodedAt geometry node_root1001001100111 polygon_root1001001100111 = true :=
  leaf_cover geometry leaf_root1001001100111 polygon_root1001001100111 (grp_root1001001100111_0 ++ (grp_root1001001100111_1 ++ (grp_root1001001100111_2 ++ (grp_root1001001100111_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100111_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100111_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001001100111_2) (K.kLeaf_vertices _ _ _ _ part_root1001001100111_3))))
    (by decide +kernel)
theorem check_root10010100 : checkDecodedAt geometry node_root10010100 polygon_root10010100 = true :=
  leaf_cover geometry leaf_root10010100 polygon_root10010100 (grp_root10010100_0)
    (K.kLeaf_vertices _ _ _ _ part_root10010100_0)
    (by decide +kernel)
theorem check_root10010111 : checkDecodedAt geometry node_root10010111 polygon_root10010111 = true :=
  leaf_cover geometry leaf_root10010111 polygon_root10010111 (grp_root10010111_0 ++ (grp_root10010111_1))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10010111_0) (K.kLeaf_vertices _ _ _ _ part_root10010111_1))
    (by decide +kernel)
theorem check_root100111001 : checkDecodedAt geometry node_root100111001 polygon_root100111001 = true :=
  leaf_cover geometry leaf_root100111001 polygon_root100111001 (grp_root100111001_0 ++ (grp_root100111001_1 ++ (grp_root100111001_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111001_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111001_1) (K.kLeaf_vertices _ _ _ _ part_root100111001_2)))
    (by decide +kernel)
theorem check_root10011101000000010 : checkDecodedAt geometry node_root10011101000000010 polygon_root10011101000000010 = true :=
  leaf_cover geometry leaf_root10011101000000010 polygon_root10011101000000010 (grp_root10011101000000010_0 ++ (grp_root10011101000000010_1 ++ (grp_root10011101000000010_2 ++ (grp_root10011101000000010_3 ++ (grp_root10011101000000010_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000010_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101000000010_3) (K.kLeaf_vertices _ _ _ _ part_root10011101000000010_4)))))
    (by decide +kernel)
theorem check_root1001110100000010001 : checkDecodedAt geometry node_root1001110100000010001 polygon_root1001110100000010001 = true :=
  leaf_cover geometry leaf_root1001110100000010001 polygon_root1001110100000010001 (grp_root1001110100000010001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001110100000010001_0)
    (by decide +kernel)
theorem check_root100111010000010010 : checkDecodedAt geometry node_root100111010000010010 polygon_root100111010000010010 = true :=
  leaf_cover geometry leaf_root100111010000010010 polygon_root100111010000010010 (grp_root100111010000010010_0 ++ (grp_root100111010000010010_1 ++ (grp_root100111010000010010_2 ++ (grp_root100111010000010010_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010010_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010010_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000010010_2) (K.kLeaf_vertices _ _ _ _ part_root100111010000010010_3))))
    (by decide +kernel)
theorem check_root100111010000011 : checkDecodedAt geometry node_root100111010000011 polygon_root100111010000011 = true :=
  leaf_cover geometry leaf_root100111010000011 polygon_root100111010000011 (grp_root100111010000011_0 ++ (grp_root100111010000011_1 ++ (grp_root100111010000011_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000011_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111010000011_1) (K.kLeaf_vertices _ _ _ _ part_root100111010000011_2)))
    (by decide +kernel)
theorem check_root10011101010000000 : checkDecodedAt geometry node_root10011101010000000 polygon_root10011101010000000 = true :=
  leaf_cover geometry leaf_root10011101010000000 polygon_root10011101010000000 (grp_root10011101010000000_0 ++ (grp_root10011101010000000_1 ++ (grp_root10011101010000000_2 ++ (grp_root10011101010000000_3 ++ (grp_root10011101010000000_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010000000_3) (K.kLeaf_vertices _ _ _ _ part_root10011101010000000_4)))))
    (by decide +kernel)
theorem check_root1001110101000001 : checkDecodedAt geometry node_root1001110101000001 polygon_root1001110101000001 = true :=
  leaf_cover geometry leaf_root1001110101000001 polygon_root1001110101000001 (grp_root1001110101000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001110101000001_0)
    (by decide +kernel)
theorem check_root10011101010110 : checkDecodedAt geometry node_root10011101010110 polygon_root10011101010110 = true :=
  leaf_cover geometry leaf_root10011101010110 polygon_root10011101010110 (grp_root10011101010110_0 ++ (grp_root10011101010110_1 ++ (grp_root10011101010110_2 ++ (grp_root10011101010110_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010110_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010110_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010110_2) (K.kLeaf_vertices _ _ _ _ part_root10011101010110_3))))
    (by decide +kernel)
theorem check_root10011101010111 : checkDecodedAt geometry node_root10011101010111 polygon_root10011101010111 = true :=
  leaf_cover geometry leaf_root10011101010111 polygon_root10011101010111 (grp_root10011101010111_0 ++ (grp_root10011101010111_1 ++ (grp_root10011101010111_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010111_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101010111_1) (K.kLeaf_vertices _ _ _ _ part_root10011101010111_2)))
    (by decide +kernel)
theorem check_root1001110110000101 : checkDecodedAt geometry node_root1001110110000101 polygon_root1001110110000101 = true :=
  leaf_cover geometry leaf_root1001110110000101 polygon_root1001110110000101 (grp_root1001110110000101_0 ++ (grp_root1001110110000101_1 ++ (grp_root1001110110000101_2 ++ (grp_root1001110110000101_3))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000101_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root1001110110000101_2) (K.kLeaf_vertices _ _ _ _ part_root1001110110000101_3))))
    (by decide +kernel)
theorem check_root10011101100010000000000 : checkDecodedAt geometry node_root10011101100010000000000 polygon_root10011101100010000000000 = true :=
  leaf_cover geometry leaf_root10011101100010000000000 polygon_root10011101100010000000000 (grp_root10011101100010000000000_0 ++ (grp_root10011101100010000000000_1 ++ (grp_root10011101100010000000000_2 ++ (grp_root10011101100010000000000_3 ++ (grp_root10011101100010000000000_4 ++ (grp_root10011101100010000000000_5))))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000000_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000000_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000000_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000000_3) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000000_4) (K.kLeaf_vertices _ _ _ _ part_root10011101100010000000000_5))))))
    (by decide +kernel)
theorem check_root1001110110001000001 : checkDecodedAt geometry node_root1001110110001000001 polygon_root1001110110001000001 = true :=
  leaf_cover geometry leaf_root1001110110001000001 polygon_root1001110110001000001 (grp_root1001110110001000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root1001110110001000001_0)
    (by decide +kernel)
theorem check_root100111011001 : checkDecodedAt geometry node_root100111011001 polygon_root100111011001 = true :=
  leaf_cover geometry leaf_root100111011001 polygon_root100111011001 (grp_root100111011001_0)
    (K.kLeaf_vertices _ _ _ _ part_root100111011001_0)
    (by decide +kernel)
theorem check_root10011101101 : checkDecodedAt geometry node_root10011101101 polygon_root10011101101 = true :=
  leaf_cover geometry leaf_root10011101101 polygon_root10011101101 (grp_root10011101101_0 ++ (grp_root10011101101_1 ++ (grp_root10011101101_2)))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101101_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root10011101101_1) (K.kLeaf_vertices _ _ _ _ part_root10011101101_2)))
    (by decide +kernel)
theorem check_root100111100 : checkDecodedAt geometry node_root100111100 polygon_root100111100 = true :=
  leaf_cover geometry leaf_root100111100 polygon_root100111100 (grp_root100111100_0 ++ (grp_root100111100_1 ++ (grp_root100111100_2 ++ (grp_root100111100_3 ++ (grp_root100111100_4)))))
    (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111100_0) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111100_1) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111100_2) (forall_append (K.kLeaf_vertices _ _ _ _ part_root100111100_3) (K.kLeaf_vertices _ _ _ _ part_root100111100_4)))))
    (by decide +kernel)
theorem check_root101001 : checkDecodedAt geometry node_root101001 polygon_root101001 = true :=
  leaf_cover geometry leaf_root101001 polygon_root101001 (grp_root101001_0)
    (K.kLeaf_vertices _ _ _ _ part_root101001_0)
    (by decide +kernel)
theorem check_root10110000001 : checkDecodedAt geometry node_root10110000001 polygon_root10110000001 = true :=
  leaf_cover geometry leaf_root10110000001 polygon_root10110000001 (grp_root10110000001_0)
    (K.kLeaf_vertices _ _ _ _ part_root10110000001_0)
    (by decide +kernel)
theorem check_root10111 : checkDecodedAt geometry node_root10111 polygon_root10111 = true :=
  leaf_cover geometry leaf_root10111 polygon_root10111 (grp_root10111_0)
    (K.kLeaf_vertices _ _ _ _ part_root10111_0)
    (by decide +kernel)
theorem check_root110 : checkDecodedAt geometry node_root110 polygon_root110 = true :=
  leaf_cover geometry leaf_root110 polygon_root110 (grp_root110_0)
    (K.kLeaf_vertices _ _ _ _ part_root110_0)
    (by decide +kernel)

end
