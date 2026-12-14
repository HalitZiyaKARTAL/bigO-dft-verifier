import Submission.M106
import Submission.M107
import Submission.M108
import Submission.M109
import Submission.M85
import Submission.M86
import Submission.M87
import Submission.M88
import Submission.M89

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.PriceTreeReplay
open APSP.PriceCertificate.ActionReplay APSP.PriceCertificate.CertificateReflection

theorem check_root1110 : checkDecodedAt geometry node_root1110 polygon_root1110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root11100 clip_root11101 check_root11100 check_root11101
theorem check_root111 : checkDecodedAt geometry node_root111 polygon_root111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1110 clip_root1111 check_root1110 check_root1111
theorem check_root11 : checkDecodedAt geometry node_root11 polygon_root11 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root110 clip_root111 check_root110 check_root111
theorem check_root101100000000 : checkDecodedAt geometry node_root101100000000 polygon_root101100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1011000000000 clip_root1011000000001 check_root1011000000000 check_root1011000000001
theorem check_root10110000000 : checkDecodedAt geometry node_root10110000000 polygon_root10110000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root101100000000 clip_root101100000001 check_root101100000000 check_root101100000001
theorem check_root1011000000 : checkDecodedAt geometry node_root1011000000 polygon_root1011000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10110000000 clip_root10110000001 check_root10110000000 check_root10110000001
theorem check_root101100000 : checkDecodedAt geometry node_root101100000 polygon_root101100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1011000000 clip_root1011000001 check_root1011000000 check_root1011000001
theorem check_root10110000 : checkDecodedAt geometry node_root10110000 polygon_root10110000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root101100000 clip_root101100001 check_root101100000 check_root101100001
theorem check_root1011000 : checkDecodedAt geometry node_root1011000 polygon_root1011000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10110000 clip_root10110001 check_root10110000 check_root10110001
theorem check_root101100 : checkDecodedAt geometry node_root101100 polygon_root101100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1011000 clip_root1011001 check_root1011000 check_root1011001
theorem check_root10110 : checkDecodedAt geometry node_root10110 polygon_root10110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root101100 clip_root101101 check_root101100 check_root101101
theorem check_root1011 : checkDecodedAt geometry node_root1011 polygon_root1011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10110 clip_root10111 check_root10110 check_root10111
theorem check_root10100 : checkDecodedAt geometry node_root10100 polygon_root10100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root101000 clip_root101001 check_root101000 check_root101001
theorem check_root1010 : checkDecodedAt geometry node_root1010 polygon_root1010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10100 clip_root10101 check_root10100 check_root10101
theorem check_root101 : checkDecodedAt geometry node_root101 polygon_root101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1010 clip_root1011 check_root1010 check_root1011
theorem check_root10011110 : checkDecodedAt geometry node_root10011110 polygon_root10011110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111100 clip_root100111101 check_root100111100 check_root100111101
theorem check_root1001111 : checkDecodedAt geometry node_root1001111 polygon_root1001111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011110 clip_root10011111 check_root10011110 check_root10011111
theorem check_root1001110111 : checkDecodedAt geometry node_root1001110111 polygon_root1001110111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101110 clip_root10011101111 check_root10011101110 check_root10011101111
theorem check_root1001110110001000000000 : checkDecodedAt geometry node_root1001110110001000000000 polygon_root1001110110001000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101100010000000000 clip_root10011101100010000000001 check_root10011101100010000000000 check_root10011101100010000000001
theorem check_root100111011000100000000 : checkDecodedAt geometry node_root100111011000100000000 polygon_root100111011000100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110110001000000000 clip_root1001110110001000000001 check_root1001110110001000000000 check_root1001110110001000000001
theorem check_root10011101100010000000 : checkDecodedAt geometry node_root10011101100010000000 polygon_root10011101100010000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111011000100000000 clip_root100111011000100000001 check_root100111011000100000000 check_root100111011000100000001
theorem check_root1001110110001000000 : checkDecodedAt geometry node_root1001110110001000000 polygon_root1001110110001000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101100010000000 clip_root10011101100010000001 check_root10011101100010000000 check_root10011101100010000001
theorem check_root100111011000100000 : checkDecodedAt geometry node_root100111011000100000 polygon_root100111011000100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110110001000000 clip_root1001110110001000001 check_root1001110110001000000 check_root1001110110001000001
theorem check_root10011101100010000 : checkDecodedAt geometry node_root10011101100010000 polygon_root10011101100010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111011000100000 clip_root100111011000100001 check_root100111011000100000 check_root100111011000100001
theorem check_root1001110110001000 : checkDecodedAt geometry node_root1001110110001000 polygon_root1001110110001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101100010000 clip_root10011101100010001 check_root10011101100010000 check_root10011101100010001
theorem check_root100111011000100 : checkDecodedAt geometry node_root100111011000100 polygon_root100111011000100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110110001000 clip_root1001110110001001 check_root1001110110001000 check_root1001110110001001
theorem check_root10011101100010 : checkDecodedAt geometry node_root10011101100010 polygon_root10011101100010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111011000100 clip_root100111011000101 check_root100111011000100 check_root100111011000101
theorem check_root1001110110001 : checkDecodedAt geometry node_root1001110110001 polygon_root1001110110001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101100010 clip_root10011101100011 check_root10011101100010 check_root10011101100011
theorem check_root100111011000010 : checkDecodedAt geometry node_root100111011000010 polygon_root100111011000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110110000100 clip_root1001110110000101 check_root1001110110000100 check_root1001110110000101
theorem check_root10011101100001 : checkDecodedAt geometry node_root10011101100001 polygon_root10011101100001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111011000010 clip_root100111011000011 check_root100111011000010 check_root100111011000011
theorem check_root10011101100000 : checkDecodedAt geometry node_root10011101100000 polygon_root10011101100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111011000000 clip_root100111011000001 check_root100111011000000 check_root100111011000001
theorem check_root1001110110000 : checkDecodedAt geometry node_root1001110110000 polygon_root1001110110000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101100000 clip_root10011101100001 check_root10011101100000 check_root10011101100001
theorem check_root100111011000 : checkDecodedAt geometry node_root100111011000 polygon_root100111011000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110110000 clip_root1001110110001 check_root1001110110000 check_root1001110110001
theorem check_root10011101100 : checkDecodedAt geometry node_root10011101100 polygon_root10011101100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111011000 clip_root100111011001 check_root100111011000 check_root100111011001
theorem check_root1001110110 : checkDecodedAt geometry node_root1001110110 polygon_root1001110110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101100 clip_root10011101101 check_root10011101100 check_root10011101101
theorem check_root100111011 : checkDecodedAt geometry node_root100111011 polygon_root100111011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110110 clip_root1001110111 check_root1001110110 check_root1001110111
theorem check_root1001110101011 : checkDecodedAt geometry node_root1001110101011 polygon_root1001110101011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101010110 clip_root10011101010111 check_root10011101010110 check_root10011101010111
theorem check_root100111010101 : checkDecodedAt geometry node_root100111010101 polygon_root100111010101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110101010 clip_root1001110101011 check_root1001110101010 check_root1001110101011
theorem check_root1001110101000000 : checkDecodedAt geometry node_root1001110101000000 polygon_root1001110101000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101010000000 clip_root10011101010000001 check_root10011101010000000 check_root10011101010000001
theorem check_root100111010100000 : checkDecodedAt geometry node_root100111010100000 polygon_root100111010100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110101000000 clip_root1001110101000001 check_root1001110101000000 check_root1001110101000001
theorem check_root10011101010000 : checkDecodedAt geometry node_root10011101010000 polygon_root10011101010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010100000 clip_root100111010100001 check_root100111010100000 check_root100111010100001
theorem check_root1001110101000 : checkDecodedAt geometry node_root1001110101000 polygon_root1001110101000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101010000 clip_root10011101010001 check_root10011101010000 check_root10011101010001
theorem check_root100111010100 : checkDecodedAt geometry node_root100111010100 polygon_root100111010100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110101000 clip_root1001110101001 check_root1001110101000 check_root1001110101001
theorem check_root10011101010 : checkDecodedAt geometry node_root10011101010 polygon_root10011101010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010100 clip_root100111010101 check_root100111010100 check_root100111010101
theorem check_root1001110101 : checkDecodedAt geometry node_root1001110101 polygon_root1001110101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101010 clip_root10011101011 check_root10011101010 check_root10011101011
theorem check_root1001110100010 : checkDecodedAt geometry node_root1001110100010 polygon_root1001110100010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000100 clip_root10011101000101 check_root10011101000100 check_root10011101000101
theorem check_root100111010001 : checkDecodedAt geometry node_root100111010001 polygon_root100111010001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100010 clip_root1001110100011 check_root1001110100010 check_root1001110100011
theorem check_root10011101000001010 : checkDecodedAt geometry node_root10011101000001010 polygon_root10011101000001010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010000010100 clip_root100111010000010101 check_root100111010000010100 check_root100111010000010101
theorem check_root1001110100000101 : checkDecodedAt geometry node_root1001110100000101 polygon_root1001110100000101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000001010 clip_root10011101000001011 check_root10011101000001010 check_root10011101000001011
theorem check_root10011101000001001 : checkDecodedAt geometry node_root10011101000001001 polygon_root10011101000001001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010000010010 clip_root100111010000010011 check_root100111010000010010 check_root100111010000010011
theorem check_root1001110100000100 : checkDecodedAt geometry node_root1001110100000100 polygon_root1001110100000100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000001000 clip_root10011101000001001 check_root10011101000001000 check_root10011101000001001
theorem check_root100111010000010 : checkDecodedAt geometry node_root100111010000010 polygon_root100111010000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100000100 clip_root1001110100000101 check_root1001110100000100 check_root1001110100000101
theorem check_root10011101000001 : checkDecodedAt geometry node_root10011101000001 polygon_root10011101000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010000010 clip_root100111010000011 check_root100111010000010 check_root100111010000011
theorem check_root100111010000001000 : checkDecodedAt geometry node_root100111010000001000 polygon_root100111010000001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100000010000 clip_root1001110100000010001 check_root1001110100000010000 check_root1001110100000010001
theorem check_root10011101000000100 : checkDecodedAt geometry node_root10011101000000100 polygon_root10011101000000100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010000001000 clip_root100111010000001001 check_root100111010000001000 check_root100111010000001001
theorem check_root1001110100000010 : checkDecodedAt geometry node_root1001110100000010 polygon_root1001110100000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000000100 clip_root10011101000000101 check_root10011101000000100 check_root10011101000000101
theorem check_root100111010000001 : checkDecodedAt geometry node_root100111010000001 polygon_root100111010000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100000010 clip_root1001110100000011 check_root1001110100000010 check_root1001110100000011
theorem check_root1001110100000001 : checkDecodedAt geometry node_root1001110100000001 polygon_root1001110100000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000000010 clip_root10011101000000011 check_root10011101000000010 check_root10011101000000011
theorem check_root1001110100000000 : checkDecodedAt geometry node_root1001110100000000 polygon_root1001110100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000000000 clip_root10011101000000001 check_root10011101000000000 check_root10011101000000001
theorem check_root100111010000000 : checkDecodedAt geometry node_root100111010000000 polygon_root100111010000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100000000 clip_root1001110100000001 check_root1001110100000000 check_root1001110100000001
theorem check_root10011101000000 : checkDecodedAt geometry node_root10011101000000 polygon_root10011101000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010000000 clip_root100111010000001 check_root100111010000000 check_root100111010000001
theorem check_root1001110100000 : checkDecodedAt geometry node_root1001110100000 polygon_root1001110100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000000 clip_root10011101000001 check_root10011101000000 check_root10011101000001
theorem check_root100111010000 : checkDecodedAt geometry node_root100111010000 polygon_root100111010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100000 clip_root1001110100001 check_root1001110100000 check_root1001110100001
theorem check_root10011101000 : checkDecodedAt geometry node_root10011101000 polygon_root10011101000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010000 clip_root100111010001 check_root100111010000 check_root100111010001
theorem check_root1001110100 : checkDecodedAt geometry node_root1001110100 polygon_root1001110100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011101000 clip_root10011101001 check_root10011101000 check_root10011101001
theorem check_root100111010 : checkDecodedAt geometry node_root100111010 polygon_root100111010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110100 clip_root1001110101 check_root1001110100 check_root1001110101
theorem check_root10011101 : checkDecodedAt geometry node_root10011101 polygon_root10011101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111010 clip_root100111011 check_root100111010 check_root100111011
theorem check_root100111000 : checkDecodedAt geometry node_root100111000 polygon_root100111000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110000 clip_root1001110001 check_root1001110000 check_root1001110001
theorem check_root10011100 : checkDecodedAt geometry node_root10011100 polygon_root10011100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100111000 clip_root100111001 check_root100111000 check_root100111001
theorem check_root1001110 : checkDecodedAt geometry node_root1001110 polygon_root1001110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10011100 clip_root10011101 check_root10011100 check_root10011101
theorem check_root100111 : checkDecodedAt geometry node_root100111 polygon_root100111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001110 clip_root1001111 check_root1001110 check_root1001111
theorem check_root10011 : checkDecodedAt geometry node_root10011 polygon_root10011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100110 clip_root100111 check_root100110 check_root100111
theorem check_root10010110 : checkDecodedAt geometry node_root10010110 polygon_root10010110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100101100 clip_root100101101 check_root100101100 check_root100101101
theorem check_root1001011 : checkDecodedAt geometry node_root1001011 polygon_root1001011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010110 clip_root10010111 check_root10010110 check_root10010111
theorem check_root1001010 : checkDecodedAt geometry node_root1001010 polygon_root1001010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010100 clip_root10010101 check_root10010100 check_root10010101
theorem check_root100101 : checkDecodedAt geometry node_root100101 polygon_root100101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001010 clip_root1001011 check_root1001010 check_root1001011
theorem check_root10010011100 : checkDecodedAt geometry node_root10010011100 polygon_root10010011100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100111000 clip_root100100111001 check_root100100111000 check_root100100111001
theorem check_root1001001110 : checkDecodedAt geometry node_root1001001110 polygon_root1001001110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010011100 clip_root10010011101 check_root10010011100 check_root10010011101
theorem check_root100100111 : checkDecodedAt geometry node_root100100111 polygon_root100100111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001110 clip_root1001001111 check_root1001001110 check_root1001001111
theorem check_root10010011001100000001 : checkDecodedAt geometry node_root10010011001100000001 polygon_root10010011001100000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110011000000010 clip_root100100110011000000011 check_root100100110011000000010 check_root100100110011000000011
theorem check_root1001001100110000000 : checkDecodedAt geometry node_root1001001100110000000 polygon_root1001001100110000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010011001100000000 clip_root10010011001100000001 check_root10010011001100000000 check_root10010011001100000001
theorem check_root100100110011000000 : checkDecodedAt geometry node_root100100110011000000 polygon_root100100110011000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001100110000000 clip_root1001001100110000001 check_root1001001100110000000 check_root1001001100110000001
theorem check_root10010011001100000 : checkDecodedAt geometry node_root10010011001100000 polygon_root10010011001100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110011000000 clip_root100100110011000001 check_root100100110011000000 check_root100100110011000001
theorem check_root1001001100110000 : checkDecodedAt geometry node_root1001001100110000 polygon_root1001001100110000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010011001100000 clip_root10010011001100001 check_root10010011001100000 check_root10010011001100001
theorem check_root100100110011000 : checkDecodedAt geometry node_root100100110011000 polygon_root100100110011000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001100110000 clip_root1001001100110001 check_root1001001100110000 check_root1001001100110001
theorem check_root10010011001100 : checkDecodedAt geometry node_root10010011001100 polygon_root10010011001100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110011000 clip_root100100110011001 check_root100100110011000 check_root100100110011001
theorem check_root1001001100110 : checkDecodedAt geometry node_root1001001100110 polygon_root1001001100110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010011001100 clip_root10010011001101 check_root10010011001100 check_root10010011001101
theorem check_root100100110011 : checkDecodedAt geometry node_root100100110011 polygon_root100100110011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001100110 clip_root1001001100111 check_root1001001100110 check_root1001001100111
theorem check_root10010011001 : checkDecodedAt geometry node_root10010011001 polygon_root10010011001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110010 clip_root100100110011 check_root100100110010 check_root100100110011
theorem check_root10010011000010 : checkDecodedAt geometry node_root10010011000010 polygon_root10010011000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110000100 clip_root100100110000101 check_root100100110000100 check_root100100110000101
theorem check_root1001001100001 : checkDecodedAt geometry node_root1001001100001 polygon_root1001001100001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010011000010 clip_root10010011000011 check_root10010011000010 check_root10010011000011
theorem check_root100100110000 : checkDecodedAt geometry node_root100100110000 polygon_root100100110000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001100000 clip_root1001001100001 check_root1001001100000 check_root1001001100001
theorem check_root10010011000 : checkDecodedAt geometry node_root10010011000 polygon_root10010011000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110000 clip_root100100110001 check_root100100110000 check_root100100110001
theorem check_root1001001100 : checkDecodedAt geometry node_root1001001100 polygon_root1001001100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010011000 clip_root10010011001 check_root10010011000 check_root10010011001
theorem check_root100100110 : checkDecodedAt geometry node_root100100110 polygon_root100100110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001100 clip_root1001001101 check_root1001001100 check_root1001001101
theorem check_root10010011 : checkDecodedAt geometry node_root10010011 polygon_root10010011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100110 clip_root100100111 check_root100100110 check_root100100111
theorem check_root100100101 : checkDecodedAt geometry node_root100100101 polygon_root100100101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001010 clip_root1001001011 check_root1001001010 check_root1001001011
theorem check_root100100100010 : checkDecodedAt geometry node_root100100100010 polygon_root100100100010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001000100 clip_root1001001000101 check_root1001001000100 check_root1001001000101
theorem check_root10010010001 : checkDecodedAt geometry node_root10010010001 polygon_root10010010001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100100010 clip_root100100100011 check_root100100100010 check_root100100100011
theorem check_root10010010000000 : checkDecodedAt geometry node_root10010010000000 polygon_root10010010000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100100000000 clip_root100100100000001 check_root100100100000000 check_root100100100000001
theorem check_root1001001000000 : checkDecodedAt geometry node_root1001001000000 polygon_root1001001000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010010000000 clip_root10010010000001 check_root10010010000000 check_root10010010000001
theorem check_root100100100000 : checkDecodedAt geometry node_root100100100000 polygon_root100100100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001000000 clip_root1001001000001 check_root1001001000000 check_root1001001000001
theorem check_root10010010000 : checkDecodedAt geometry node_root10010010000 polygon_root10010010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100100000 clip_root100100100001 check_root100100100000 check_root100100100001
theorem check_root1001001000 : checkDecodedAt geometry node_root1001001000 polygon_root1001001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010010000 clip_root10010010001 check_root10010010000 check_root10010010001
theorem check_root100100100 : checkDecodedAt geometry node_root100100100 polygon_root100100100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001001000 clip_root1001001001 check_root1001001000 check_root1001001001
theorem check_root10010010 : checkDecodedAt geometry node_root10010010 polygon_root10010010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100100 clip_root100100101 check_root100100100 check_root100100101
theorem check_root1001001 : checkDecodedAt geometry node_root1001001 polygon_root1001001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010010 clip_root10010011 check_root10010010 check_root10010011
theorem check_root100100000000010 : checkDecodedAt geometry node_root100100000000010 polygon_root100100000000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001000000000100 clip_root1001000000000101 check_root1001000000000100 check_root1001000000000101
theorem check_root10010000000001 : checkDecodedAt geometry node_root10010000000001 polygon_root10010000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100000000010 clip_root100100000000011 check_root100100000000010 check_root100100000000011
theorem check_root1001000000000 : checkDecodedAt geometry node_root1001000000000 polygon_root1001000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010000000000 clip_root10010000000001 check_root10010000000000 check_root10010000000001
theorem check_root100100000000 : checkDecodedAt geometry node_root100100000000 polygon_root100100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001000000000 clip_root1001000000001 check_root1001000000000 check_root1001000000001
theorem check_root10010000000 : checkDecodedAt geometry node_root10010000000 polygon_root10010000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100000000 clip_root100100000001 check_root100100000000 check_root100100000001
theorem check_root1001000000 : checkDecodedAt geometry node_root1001000000 polygon_root1001000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010000000 clip_root10010000001 check_root10010000000 check_root10010000001
theorem check_root100100000 : checkDecodedAt geometry node_root100100000 polygon_root100100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001000000 clip_root1001000001 check_root1001000000 check_root1001000001
theorem check_root10010000 : checkDecodedAt geometry node_root10010000 polygon_root10010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100000 clip_root100100001 check_root100100000 check_root100100001
theorem check_root1001000 : checkDecodedAt geometry node_root1001000 polygon_root1001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010000 clip_root10010001 check_root10010000 check_root10010001
theorem check_root100100 : checkDecodedAt geometry node_root100100 polygon_root100100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1001000 clip_root1001001 check_root1001000 check_root1001001
theorem check_root10010 : checkDecodedAt geometry node_root10010 polygon_root10010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100100 clip_root100101 check_root100100 check_root100101
theorem check_root1001 : checkDecodedAt geometry node_root1001 polygon_root1001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10010 clip_root10011 check_root10010 check_root10011
theorem check_root1000110 : checkDecodedAt geometry node_root1000110 polygon_root1000110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001100 clip_root10001101 check_root10001100 check_root10001101
theorem check_root100011 : checkDecodedAt geometry node_root100011 polygon_root100011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000110 clip_root1000111 check_root1000110 check_root1000111
theorem check_root10001010 : checkDecodedAt geometry node_root10001010 polygon_root10001010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010100 clip_root100010101 check_root100010100 check_root100010101
theorem check_root1000101 : checkDecodedAt geometry node_root1000101 polygon_root1000101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001010 clip_root10001011 check_root10001010 check_root10001011
theorem check_root100010010100 : checkDecodedAt geometry node_root100010010100 polygon_root100010010100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100101000 clip_root1000100101001 check_root1000100101000 check_root1000100101001
theorem check_root10001001010 : checkDecodedAt geometry node_root10001001010 polygon_root10001001010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010010100 clip_root100010010101 check_root100010010100 check_root100010010101
theorem check_root1000100101 : checkDecodedAt geometry node_root1000100101 polygon_root1000100101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001001010 clip_root10001001011 check_root10001001010 check_root10001001011
theorem check_root1000100100000 : checkDecodedAt geometry node_root1000100100000 polygon_root1000100100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001001000000 clip_root10001001000001 check_root10001001000000 check_root10001001000001
theorem check_root100010010000 : checkDecodedAt geometry node_root100010010000 polygon_root100010010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100100000 clip_root1000100100001 check_root1000100100000 check_root1000100100001
theorem check_root10001001000 : checkDecodedAt geometry node_root10001001000 polygon_root10001001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010010000 clip_root100010010001 check_root100010010000 check_root100010010001
theorem check_root1000100100 : checkDecodedAt geometry node_root1000100100 polygon_root1000100100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001001000 clip_root10001001001 check_root10001001000 check_root10001001001
theorem check_root100010010 : checkDecodedAt geometry node_root100010010 polygon_root100010010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100100 clip_root1000100101 check_root1000100100 check_root1000100101
theorem check_root10001001 : checkDecodedAt geometry node_root10001001 polygon_root10001001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010010 clip_root100010011 check_root100010010 check_root100010011
theorem check_root100010001 : checkDecodedAt geometry node_root100010001 polygon_root100010001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100010 clip_root1000100011 check_root1000100010 check_root1000100011
theorem check_root100010000100000000001 : checkDecodedAt geometry node_root100010000100000000001 polygon_root100010000100000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100001000000000010 clip_root1000100001000000000011 check_root1000100001000000000010 check_root1000100001000000000011
theorem check_root10001000010000000000 : checkDecodedAt geometry node_root10001000010000000000 polygon_root10001000010000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000100000000000 clip_root100010000100000000001 check_root100010000100000000000 check_root100010000100000000001
theorem check_root1000100001000000000 : checkDecodedAt geometry node_root1000100001000000000 polygon_root1000100001000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000010000000000 clip_root10001000010000000001 check_root10001000010000000000 check_root10001000010000000001
theorem check_root100010000100000000 : checkDecodedAt geometry node_root100010000100000000 polygon_root100010000100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100001000000000 clip_root1000100001000000001 check_root1000100001000000000 check_root1000100001000000001
theorem check_root10001000010000000 : checkDecodedAt geometry node_root10001000010000000 polygon_root10001000010000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000100000000 clip_root100010000100000001 check_root100010000100000000 check_root100010000100000001
theorem check_root1000100001000000 : checkDecodedAt geometry node_root1000100001000000 polygon_root1000100001000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000010000000 clip_root10001000010000001 check_root10001000010000000 check_root10001000010000001
theorem check_root100010000100000 : checkDecodedAt geometry node_root100010000100000 polygon_root100010000100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100001000000 clip_root1000100001000001 check_root1000100001000000 check_root1000100001000001
theorem check_root10001000010000 : checkDecodedAt geometry node_root10001000010000 polygon_root10001000010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000100000 clip_root100010000100001 check_root100010000100000 check_root100010000100001
theorem check_root1000100001000 : checkDecodedAt geometry node_root1000100001000 polygon_root1000100001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000010000 clip_root10001000010001 check_root10001000010000 check_root10001000010001
theorem check_root100010000100 : checkDecodedAt geometry node_root100010000100 polygon_root100010000100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100001000 clip_root1000100001001 check_root1000100001000 check_root1000100001001
theorem check_root10001000010 : checkDecodedAt geometry node_root10001000010 polygon_root10001000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000100 clip_root100010000101 check_root100010000100 check_root100010000101
theorem check_root1000100001 : checkDecodedAt geometry node_root1000100001 polygon_root1000100001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000010 clip_root10001000011 check_root10001000010 check_root10001000011
theorem check_root10001000001 : checkDecodedAt geometry node_root10001000001 polygon_root10001000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000010 clip_root100010000011 check_root100010000010 check_root100010000011
theorem check_root1000100000010 : checkDecodedAt geometry node_root1000100000010 polygon_root1000100000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000000100 clip_root10001000000101 check_root10001000000100 check_root10001000000101
theorem check_root100010000001 : checkDecodedAt geometry node_root100010000001 polygon_root100010000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100000010 clip_root1000100000011 check_root1000100000010 check_root1000100000011
theorem check_root1000100000000001 : checkDecodedAt geometry node_root1000100000000001 polygon_root1000100000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000000000010 clip_root10001000000000011 check_root10001000000000010 check_root10001000000000011
theorem check_root1000100000000000100 : checkDecodedAt geometry node_root1000100000000000100 polygon_root1000100000000000100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000000000001000 clip_root10001000000000001001 check_root10001000000000001000 check_root10001000000000001001
theorem check_root100010000000000010 : checkDecodedAt geometry node_root100010000000000010 polygon_root100010000000000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100000000000100 clip_root1000100000000000101 check_root1000100000000000100 check_root1000100000000000101
theorem check_root10001000000000001 : checkDecodedAt geometry node_root10001000000000001 polygon_root10001000000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000000000010 clip_root100010000000000011 check_root100010000000000010 check_root100010000000000011
theorem check_root10001000000000000 : checkDecodedAt geometry node_root10001000000000000 polygon_root10001000000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000000000000 clip_root100010000000000001 check_root100010000000000000 check_root100010000000000001
theorem check_root1000100000000000 : checkDecodedAt geometry node_root1000100000000000 polygon_root1000100000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000000000000 clip_root10001000000000001 check_root10001000000000000 check_root10001000000000001
theorem check_root100010000000000 : checkDecodedAt geometry node_root100010000000000 polygon_root100010000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100000000000 clip_root1000100000000001 check_root1000100000000000 check_root1000100000000001
theorem check_root10001000000000 : checkDecodedAt geometry node_root10001000000000 polygon_root10001000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000000000 clip_root100010000000001 check_root100010000000000 check_root100010000000001
theorem check_root1000100000000 : checkDecodedAt geometry node_root1000100000000 polygon_root1000100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000000000 clip_root10001000000001 check_root10001000000000 check_root10001000000001
theorem check_root100010000000 : checkDecodedAt geometry node_root100010000000 polygon_root100010000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100000000 clip_root1000100000001 check_root1000100000000 check_root1000100000001
theorem check_root10001000000 : checkDecodedAt geometry node_root10001000000 polygon_root10001000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000000 clip_root100010000001 check_root100010000000 check_root100010000001
theorem check_root1000100000 : checkDecodedAt geometry node_root1000100000 polygon_root1000100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000000 clip_root10001000001 check_root10001000000 check_root10001000001
theorem check_root100010000 : checkDecodedAt geometry node_root100010000 polygon_root100010000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100000 clip_root1000100001 check_root1000100000 check_root1000100001
theorem check_root10001000 : checkDecodedAt geometry node_root10001000 polygon_root10001000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010000 clip_root100010001 check_root100010000 check_root100010001
theorem check_root1000100 : checkDecodedAt geometry node_root1000100 polygon_root1000100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10001000 clip_root10001001 check_root10001000 check_root10001001
theorem check_root100010 : checkDecodedAt geometry node_root100010 polygon_root100010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000100 clip_root1000101 check_root1000100 check_root1000101
theorem check_root10001 : checkDecodedAt geometry node_root10001 polygon_root10001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100010 clip_root100011 check_root100010 check_root100011
theorem check_root10000111 : checkDecodedAt geometry node_root10000111 polygon_root10000111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100001110 clip_root100001111 check_root100001110 check_root100001111
theorem check_root10000110 : checkDecodedAt geometry node_root10000110 polygon_root10000110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100001100 clip_root100001101 check_root100001100 check_root100001101
theorem check_root1000011 : checkDecodedAt geometry node_root1000011 polygon_root1000011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000110 clip_root10000111 check_root10000110 check_root10000111
theorem check_root100001 : checkDecodedAt geometry node_root100001 polygon_root100001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000010 clip_root1000011 check_root1000010 check_root1000011
theorem check_root10000011 : checkDecodedAt geometry node_root10000011 polygon_root10000011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000110 clip_root100000111 check_root100000110 check_root100000111
theorem check_root1000001 : checkDecodedAt geometry node_root1000001 polygon_root1000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000010 clip_root10000011 check_root10000010 check_root10000011
theorem check_root10000001 : checkDecodedAt geometry node_root10000001 polygon_root10000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000010 clip_root100000011 check_root100000010 check_root100000011
theorem check_root100000001 : checkDecodedAt geometry node_root100000001 polygon_root100000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000010 clip_root1000000011 check_root1000000010 check_root1000000011
theorem check_root100000000111 : checkDecodedAt geometry node_root100000000111 polygon_root100000000111 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000001110 clip_root1000000001111 check_root1000000001110 check_root1000000001111
theorem check_root10000000011 : checkDecodedAt geometry node_root10000000011 polygon_root10000000011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000110 clip_root100000000111 check_root100000000110 check_root100000000111
theorem check_root100000000101 : checkDecodedAt geometry node_root100000000101 polygon_root100000000101 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000001010 clip_root1000000001011 check_root1000000001010 check_root1000000001011
theorem check_root10000000010 : checkDecodedAt geometry node_root10000000010 polygon_root10000000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000100 clip_root100000000101 check_root100000000100 check_root100000000101
theorem check_root1000000001 : checkDecodedAt geometry node_root1000000001 polygon_root1000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000010 clip_root10000000011 check_root10000000010 check_root10000000011
theorem check_root10000000001 : checkDecodedAt geometry node_root10000000001 polygon_root10000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000010 clip_root100000000011 check_root100000000010 check_root100000000011
theorem check_root10000000000110 : checkDecodedAt geometry node_root10000000000110 polygon_root10000000000110 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000001100 clip_root100000000001101 check_root100000000001100 check_root100000000001101
theorem check_root1000000000011 : checkDecodedAt geometry node_root1000000000011 polygon_root1000000000011 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000000110 clip_root10000000000111 check_root10000000000110 check_root10000000000111
theorem check_root1000000000010 : checkDecodedAt geometry node_root1000000000010 polygon_root1000000000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000000100 clip_root10000000000101 check_root10000000000100 check_root10000000000101
theorem check_root100000000001 : checkDecodedAt geometry node_root100000000001 polygon_root100000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000000010 clip_root1000000000011 check_root1000000000010 check_root1000000000011
theorem check_root10000000000010 : checkDecodedAt geometry node_root10000000000010 polygon_root10000000000010 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000000100 clip_root100000000000101 check_root100000000000100 check_root100000000000101
theorem check_root1000000000001 : checkDecodedAt geometry node_root1000000000001 polygon_root1000000000001 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000000010 clip_root10000000000011 check_root10000000000010 check_root10000000000011
theorem check_root1000000000000 : checkDecodedAt geometry node_root1000000000000 polygon_root1000000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000000000 clip_root10000000000001 check_root10000000000000 check_root10000000000001
theorem check_root100000000000 : checkDecodedAt geometry node_root100000000000 polygon_root100000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000000000 clip_root1000000000001 check_root1000000000000 check_root1000000000001
theorem check_root10000000000 : checkDecodedAt geometry node_root10000000000 polygon_root10000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000000 clip_root100000000001 check_root100000000000 check_root100000000001
theorem check_root1000000000 : checkDecodedAt geometry node_root1000000000 polygon_root1000000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000000 clip_root10000000001 check_root10000000000 check_root10000000001
theorem check_root100000000 : checkDecodedAt geometry node_root100000000 polygon_root100000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000000 clip_root1000000001 check_root1000000000 check_root1000000001
theorem check_root10000000 : checkDecodedAt geometry node_root10000000 polygon_root10000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000000 clip_root100000001 check_root100000000 check_root100000001
theorem check_root1000000 : checkDecodedAt geometry node_root1000000 polygon_root1000000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000000 clip_root10000001 check_root10000000 check_root10000001
theorem check_root100000 : checkDecodedAt geometry node_root100000 polygon_root100000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000000 clip_root1000001 check_root1000000 check_root1000001
theorem check_root10000 : checkDecodedAt geometry node_root10000 polygon_root10000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100000 clip_root100001 check_root100000 check_root100001
theorem check_root1000 : checkDecodedAt geometry node_root1000 polygon_root1000 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10000 clip_root10001 check_root10000 check_root10001
theorem check_root100 : checkDecodedAt geometry node_root100 polygon_root100 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root1000 clip_root1001 check_root1000 check_root1001
theorem check_root10 : checkDecodedAt geometry node_root10 polygon_root10 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root100 clip_root101 check_root100 check_root101
theorem check_root1 : checkDecodedAt geometry node_root1 polygon_root1 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root10 clip_root11 check_root10 check_root11
theorem check_root0 : checkDecodedAt geometry node_root0 polygon_root0 = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root00 clip_root01 check_root00 check_root01
theorem check_root : checkDecodedAt geometry node_root polygon_root = true :=
  checkDecodedAt_cut _ _ _ _ _ _ _ clip_root0 clip_root1 check_root0 check_root1

/-- The kernel-checked concrete price certificate. -/
theorem concrete_price_check : checkDecoded geometry node_root = true := check_root

theorem concrete_shell_assignment (minParts : ℕ) :
    let profiles := cappedProfiles
      (fun i : Fin geometry.sizes.length => (geometry.sizes.get i : ℝ)) (geometry.v : ℝ)
    let H := Fintype.card (MenuAction geometry node_root)
    let decode := (Fintype.equivFin (MenuAction geometry node_root)).symm
    ∃ F : ℕ, 0 < F ∧ minParts ≤ F ∧ ∀ x ∈ profiles, ∃ quota : Fin H → ℕ,
      (∑ b, quota b = F) ∧
      (∀ i, (∑ b, (quota b : ℝ)/F*actionBudgetExcess geometry (List.ofFn x) (decode b).action i) ≤ 0) ∧
      ∀ (dim : ℕ) (counts : Fin F → Fin dim → ℚ) (unit : Fin dim) (B : ℚ),
        (∀ f, counts f unit = 1) → 0 ≤ B → (∀ f j, |counts f j| ≤ B) →
        ∃ a, chooseAssignment counts (fun b => (quota b : ℚ)/F) quota B = some a :=
  checkDecoded_shell_assignment geometry node_root concrete_price_check
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) minParts


end
