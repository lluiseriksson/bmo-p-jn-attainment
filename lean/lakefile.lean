import Lake
open Lake DSL

package «bmo-p-jn-attainment» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib BmoPAttainment where
  roots := #[`BmoPAttainment]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
