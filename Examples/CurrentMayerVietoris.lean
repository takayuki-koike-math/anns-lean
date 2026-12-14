module

import ANNS.ChapterI.CurrentMayerVietorisQuotients

/-! The actual LF-current quotients on arbitrary open subsets of R^3.
The connecting map lowers test degree; hence it raises geometric degree. -/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
open ANNS ANNS.EuclideanCurrents ANNS.CurrentMayerVietoris TopologicalSpace

variable (U V : Opens (Fin 3 → ℝ))

example : Cohomology (F := ℂ) (U ⊓ V) 2 →ₗ[ℂ] Cohomology (F := ℂ) (U ⊔ V) 1 :=
  connectingOnQuotients U V 1

example : (restrictionOnQuotients (F := ℂ) U V 1).range=(differenceOnQuotients U V 1).ker :=
  exact_quotients_at_pair U V 1

example : (connectingOnQuotients (F := ℂ) U V 1).range=(restrictionOnQuotients U V 1).ker :=
  exact_quotients_at_union U V 1

example : (differenceOnQuotients (F := ℂ) U V 2).range=(connectingOnQuotients U V 1).ker :=
  exact_quotients_at_intersection U V 1
