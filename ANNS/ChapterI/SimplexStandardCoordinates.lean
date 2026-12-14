module

public import ANNS.ChapterI.SimplexFaceIdentities
public import ANNS.ChapterI.SubdivisionAffineSimplex

/-! # The integration simplex and mathlib's standard simplex

The actual closed inequality simplex is homeomorphic to the barycentric
standard simplex used by ordinary singular chains. The maps insert the
zeroth barycentric coordinate or discard it, respectively.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Convexity
open scoped BigOperators

namespace ANNS.SimplexCurrents
open BoxFormStokes

def toStandard (n : ℕ) (x : simplex n) : StdSimplex ℝ (Fin (n+1)) where
  weights := Finsupp.equivFunOnFinite.symm (barycentric n x.val)
  nonneg := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [barycentric,height] using sub_nonneg.mpr x.property.2
    | succ i => simpa [barycentric] using x.property.1 i
  total := by simpa [Finsupp.sum_fintype] using barycentric_sum n x.val

theorem toStandard_weights (n : ℕ) (x : simplex n) (i : Fin (n+1)) :
    (toStandard n x).weights i=barycentric n x.val i := rfl

def fromStandard (n : ℕ) (w : StdSimplex ℝ (Fin (n+1))) : simplex n :=
  ⟨fun i ↦ w.weights i.succ,fun i ↦ w.weights_nonneg i.succ,by
    have h := w.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    have h0 := w.weights_nonneg 0
    linarith⟩

theorem fromStandard_toStandard (n : ℕ) (x : simplex n) : fromStandard n (toStandard n x)=x := by
  apply Subtype.ext
  rfl

theorem toStandard_fromStandard (n : ℕ) (w : StdSimplex ℝ (Fin (n+1))) :
    toStandard n (fromStandard n w)=w := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro i
  cases i using Fin.cases with
  | zero =>
    change 1-(∑ j : Fin n,w.weights j.succ)=w.weights 0
    have h := w.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    linarith
  | succ i => rfl

theorem continuous_toStandard (n : ℕ) : Continuous (toStandard n) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    change Continuous (fun x : simplex n ↦ 1-∑ j,x.val j)
    fun_prop
  | succ i =>
    change Continuous (fun x : simplex n ↦ x.val i)
    exact (continuous_apply i).comp continuous_subtypeVal

theorem continuous_fromStandard (n : ℕ) : Continuous (fromStandard n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply i.succ).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous

def standardHomeomorph (n : ℕ) : simplex n ≃ₜ StdSimplex ℝ (Fin (n+1)) where
  toFun := toStandard n
  invFun := fromStandard n
  left_inv := fromStandard_toStandard n
  right_inv := toStandard_fromStandard n
  continuous_toFun := continuous_toStandard n
  continuous_invFun := continuous_fromStandard n

end ANNS.SimplexCurrents
