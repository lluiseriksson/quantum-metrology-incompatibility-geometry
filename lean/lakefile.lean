import Lake
open Lake DSL

package «quantum-metrology-incompatibility-geometry» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «QuantumMetrologyGeometry» where
  roots := #[`QuantumMetrologyGeometry]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
