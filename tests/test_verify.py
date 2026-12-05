import json
import os
import subprocess
import sys


REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_SCRIPT = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
CERT_PATH = os.path.join(REPO_ROOT, "verify", "c10_exact_certificate.json")


def test_zero_float_script_and_determinism():
    res1 = subprocess.run([sys.executable, VERIFY_SCRIPT], capture_output=True, text=True, check=True)
    assert "AST_AUDIT: ZERO_FLOAT_AST_CLEAN" in res1.stdout
    with open(CERT_PATH, "r", encoding="utf-8") as fh:
        c1 = json.load(fh)
    sha1 = c1["master_sha256"]

    res2 = subprocess.run([sys.executable, VERIFY_SCRIPT], capture_output=True, text=True, check=True)
    assert "AST_AUDIT: ZERO_FLOAT_AST_CLEAN" in res2.stdout
    with open(CERT_PATH, "r", encoding="utf-8") as fh:
        c2 = json.load(fh)
    assert c2["master_sha256"] == sha1

    assert c1["cert_1_unassisted_minus_one_jump"]["status"] == "CERTIFIED"
    assert c1["cert_2_ancilla_three_halves_law"]["status"] == "CERTIFIED"
    assert c1["cert_3_finite_theta_cayley_be"]["status"] == "CERTIFIED"
    assert c1["cert_4_unassisted_carlen_maas_negative"]["status"] == "CERTIFIED"
    assert c1["cert_5_popa_commuting_squares"]["status"] == "CERTIFIED"
    assert c1["cert_6_reflection_sos_and_qubit_popa"]["status"] == "CERTIFIED"
    assert c1["cert_4_unassisted_carlen_maas_negative"]["strictly_below_minus_1_over_25"] is True
    assert c1["cert_5_popa_commuting_squares"]["A4_exact_saturation_ratio"] == "5/12"
    assert c1["cert_5_popa_commuting_squares"]["M2xI2_I2xM2_exact_cb_saturation_ratio"] == "3/8"
    assert c1["cert_5_popa_commuting_squares"]["WalshHadamard_d4_exact_saturation_ratio"] == "3/8"
    assert c1["cert_6_reflection_sos_and_qubit_popa"]["S3_exact_spectral_gap"] == "1/4"
    assert c1["cert_6_reflection_sos_and_qubit_popa"]["A4_noncomm_C3_exact_gap"] == "1/3"
