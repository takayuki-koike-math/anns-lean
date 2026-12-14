module

public import ANNS.ChapterI.CechCochains
public import ANNS.ChapterI.NonnegativeCohomologyMaps

/-! # Complex coefficients on the literal unrestricted Cech complex

The underlying cochains and coboundary of I.7.24 are unchanged. Complex
linearity follows from the literal finite alternating-sum formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators

namespace ANNS.CechComplexCoefficients

variable {X κ : Type*} (U : κ → Set X) (F : Type*) [AddCommGroup F] [Module ℂ F]

def differential (q : ℕ) : CechCochains.Cochain U F q →ₗ[ℂ] CechCochains.Cochain U F (q+1) where
  toFun := CechCochains.coboundary U F q
  map_add' := (CechCochains.coboundary U F q).map_add
  map_smul' z c := by
    funext t
    rw [CechCochains.coboundary_apply]
    change (∑ i : Fin (q+2),(-1 : ℤ)^i.val • (z • c (CechCochains.omitIndex U i t)))=
      z • CechCochains.coboundary U F q c t
    rw [CechCochains.coboundary_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

theorem differential_apply (q : ℕ) (c : CechCochains.Cochain U F q) (t : CechCochains.Tuple U (q+1)) :
    differential U F q c t=∑ i : Fin (q+2),(-1 : ℤ)^i.val • c (CechCochains.omitIndex U i t) :=
  CechCochains.coboundary_apply U F q c t

theorem differential_square (q : ℕ) (c : CechCochains.Cochain U F q) :
    differential U F (q+1) (differential U F q c)=0 :=
  CechCochains.coboundary_coboundary U F q c

abbrev Cohomology (q : ℕ) :=
  NonnegativeCohomology.Cohomology (differential U F) (differential_square U F) q

end ANNS.CechComplexCoefficients
