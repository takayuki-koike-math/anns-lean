module

public import ANNS.ChapterIII.SerreHomogeneousAction

/-! # ANNS III.2.132. Reconstruction from functionals on complementary scalar tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 255000
open Set Function Filter Topology Bornology ComplexTangent
open Bidegree Positivity TensorProduct
open OneOne
open scoped TensorProduct ContDiff ComplexConjugate Classical
variable {n p q k l r : ℕ} {Ω : Opens (H n)}

variable (p q : ℕ) (L : Tests Ω →ₗ[ℂ] ℂ)

/-- Testing on just the indicated basis components suffices for reconstruction. -/
def OnSlots : Prop :=
  ∀ J : Index p n, ∀ K : Index q n,
    Continuous (fun φ : Test Ω => L (φ ⊗ₜ[ℂ] monomial J K))

theorem onSlots_pick (h : OnSlots p q L) :
    Bidegree.Frame.IsCurrent (L.comp (pick p q)) := by
  intro w
  change Continuous (fun φ : Test Ω => L (∑ J : Index p n, ∑ K : Index q n,
    readCoeff J K (φ ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] monomial J K))
  simp only [readCoeff_apply,← smul_tmul',map_sum,map_smul]
  exact continuous_finsetSum _ fun J _ => continuous_finsetSum _ fun K _ =>
    (h J K).const_smul ((exteriorBasis n).repr w (Bidegree.code J K))

theorem pick_bidimension :
    Bidegree.Frame.Bidimension p q (L.comp (pick p q)) := by
  intro i j e η hη
  rw [LinearMap.comp_apply,pick_other e hη,map_zero]

variable {p q} {L : Tests Ω →ₗ[ℂ] ℂ}

def fromSlots (h : OnSlots k l L) : Currents Ω :=
  Bidegree.Frame.reconstruct (onSlots_pick _ _ _ h)

theorem fromSlots_type (hp : p+k = n) (hq : q+l = n) (h : OnSlots k l L) :
    fromSlots h ∈ forms (Current Ω) n p q := by
  have t := Bidegree.Frame.reconstruct_type (onSlots_pick _ _ _ h) (pick_bidimension k l L)
  rwa [show n-k=p by omega,show n-l=q by omega] at t

theorem fromSlots_action (h : OnSlots k l L) {η : Tests Ω}
    (t : η ∈ forms (Test Ω) n k l) : action Ω (fromSlots h) η = L η := by
  rw [fromSlots,Bidegree.Frame.action_reconstruct,LinearMap.comp_apply,pick_self t]

theorem current_onSlots (S : Currents Ω) : OnSlots k l (action Ω S) := by
  intro J K
  induction S using TensorProduct.inductionOn with
  | tmul T w =>
    simp only [action_basic]
    exact continuous_const.mul T.continuous
  | add u v a b =>
    simp only [map_add,LinearMap.add_apply]
    exact a.add b

end ANNS.ChapterIII.SupportDuality



