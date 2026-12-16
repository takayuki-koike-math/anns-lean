module

public import ANNS.ChapterIII.OkaFirst
public import ANNS.ChapterIII.MatrixKernel

/-! # ANNS III.1.43. Coherent analytic submodules and ideal sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII

open Coherence
open SheafOfModules
variable {n : ℕ} (Ω : Opens (Fin n → ℂ))

abbrev analyticModule := SheafOfModules.{0} (holomorphicSheaf Ω)
abbrev analyticUnit : analyticModule Ω := unit (holomorphicSheaf Ω)
abbrev analyticFree (I : Type) : analyticModule Ω := free I
abbrev analyticIdeal := (analyticUnit Ω).Submodule

theorem coherent_analyticFree (I : Type) [Finite I] : Coherent (analyticFree Ω I) :=
  coherent_free (theorem_1_41 n Ω) I

/-- Proposition III.1.43, allowing an arbitrary injective map and rank zero. -/
theorem proposition_1_43_of_mono {I : Type} [Finite I] {M : analyticModule Ω}
    (f : M ⟶ analyticFree Ω I) [Mono f] (h : LocallyFinitelyGenerated M) :
    Coherent M :=
  (coherent_analyticFree Ω I).sub f h

/-- ANNS v1.2, Proposition III.1.43, p.392. -/
theorem proposition_1_43 {p : ℕ} (M : (analyticFree Ω (Fin p)).Submodule)
    (h : LocallyFinitelyGenerated M.toSheafOfModules) : Coherent M.toSheafOfModules :=
  proposition_1_43_of_mono Ω M.ι h

theorem proposition_1_43_ideal (J : analyticIdeal Ω)
    (h : LocallyFinitelyGenerated J.toSheafOfModules) : Coherent J.toSheafOfModules :=
  (theorem_1_41 n Ω).sub J.ι h

theorem ideal_coherent_iff (J : analyticIdeal Ω) :
    Coherent J.toSheafOfModules ↔ LocallyFinitelyGenerated J.toSheafOfModules :=
  ⟨fun h ↦ h.1,proposition_1_43_ideal Ω J⟩

theorem analyticQuotient_coherent (J : analyticIdeal Ω)
    (h : LocallyFinitelyGenerated J.toSheafOfModules) :
    Coherent (cokernel J.ι) :=
  (theorem_1_41 n Ω).cokernel J.ι h

/-- The analytic specialization of III.1.40 on every open of Ω. -/
theorem analyticMatrixKernel {V : Opens Ω} {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) (Coeff (holomorphicSheaf Ω) V)) :
    LocallyFinitelyGenerated
      ((Slice.realize (holomorphicSheaf Ω) V).obj (kernel (matrixMap (holomorphicSheaf Ω) A))) :=
  lemma_1_40 (theorem_1_41 n Ω) A

end ANNS.ChapterIII
