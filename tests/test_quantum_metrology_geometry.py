"""Pytest suite wrapping the zero-float SymPy verification of all 5 master theorems."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

import verify_quantum_metrology_geometry as vqmg


def test_zero_float_ast_audit() -> None:
    vqmg.audit_zero_float_ast(Path(vqmg.__file__))


def test_theorem_2_1_spectral_incompatibility() -> None:
    assert vqmg.verify_theorem_2_1_spectral_incompatibility()["theorem_2_1"] == "PASS"


def test_theorem_3_1_tomography_dichotomy() -> None:
    assert vqmg.verify_theorem_3_1_tomography_dichotomy()["theorem_3_1"] == "PASS"


def test_theorem_4_1_finite_n_fujiwara_imai() -> None:
    assert vqmg.verify_theorem_4_1_finite_n_fujiwara_imai()["theorem_4_1"] == "PASS"


def test_theorem_5_1_ancilla_depolarizing() -> None:
    assert vqmg.verify_theorem_5_1_ancilla_depolarizing()["theorem_5_1"] == "PASS"


def test_theorem_6_1_qfi_wy_variance() -> None:
    assert vqmg.verify_theorem_6_1_qfi_wy_variance()["theorem_6_1"] == "PASS"
