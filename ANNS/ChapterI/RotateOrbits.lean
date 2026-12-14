module

public import ANNS.ChapterI.RotatePeriod

/-! # I.7.29 — zero, rational and irrational rotations as coverings over the circle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

variable (θ : ℝ) {z : ℂ}

def zeroSection : Leaf θ 0 ≃ₜ Circle :=
  (finiteModel (θ := θ) (z := 0) (by simp [period])).symm

theorem example_7_29_zero : restriction θ 0 = ⇑(zeroSection θ) := by
  funext y
  have h : 0 < period θ 0 := by simp [period]
  obtain ⟨x,rfl⟩ := (finiteModel h).surjective y
  change restriction θ 0 (finiteModel h x) = (finiteModel h).symm (finiteModel h x)
  rw [finiteModel_over,Homeomorph.symm_apply_apply]
  simp [period]

theorem example_7_29_rational (hz : z ≠ 0) (hθ : ∃ q : ℚ, θ = q) :
    let n := orderOf (circleCover θ)
    0 < n ∧ circleCover θ ^ n = 1 ∧
      (∀ k : ℕ, 0 < k → circleCover θ ^ k = 1 → n ≤ k) ∧
      (∃ e : Leaf θ z ≃ₜ Circle,restriction θ z = circlePower n ∘ e) ∧
      IsCoveringMap (restriction θ z) ∧
      ∀ y : Circle, Nat.card {v : Leaf θ z // restriction θ z v = y} = n := by
  intro n
  have hn : 0 < n := ((circleCover_finite_order_iff θ).mpr hθ).orderOf_pos
  let : NeZero n := ⟨hn.ne'⟩
  have hp : period θ z = n := ite_eq_right hz
  have h : 0 < period θ z := hp.symm ▸ hn
  let e := (finiteModel h).symm
  have he : restriction θ z = circlePower n ∘ e := by
    funext v
    obtain ⟨x,rfl⟩ := (finiteModel h).surjective v
    change restriction θ z (finiteModel h x) = e (e.symm x) ^ n
    rw [finiteModel_over,hp,e.apply_symm_apply]
  refine ⟨hn,pow_orderOf_eq_one _,fun _ ↦ orderOf_le_of_pow_eq_one,⟨e,he⟩,
    he.symm ▸ (circlePower_covering n).comp_homeomorph e,fun y ↦ ?_⟩
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv
    (p := fun v ↦ restriction θ z v = y) (q := fun x ↦ x ^ n = y)
    (fun v ↦ by rw [he]; rfl))).trans (circlePower_degree n y)

def infiniteModel (hz : z ≠ 0) (hθ : ¬ ∃ q : ℚ, θ = q) : ℝ ≃ₜ Leaf θ z := by
  have hp : period θ z = 0 := by
    rw [period,ite_eq_right hz,orderOf_eq_zero ((circleCover_finite_order_iff θ).not.mpr hθ)]
  have hi : Injective (param θ z) := by
    intro s t h
    obtain ⟨m,rfl⟩ := (kernel θ z s t).mp h
    simp [hp]
  exact (Equiv.ofBijective _ ⟨hi,(param_quotient θ z).surjective⟩).toHomeomorphOfContinuousOpen
    (param θ z).continuous (param_open θ z)

theorem example_7_29_irrational (hz : z ≠ 0) (hθ : ¬ ∃ q : ℚ, θ = q) :
    (∃ e : Leaf θ z ≃ₜ ℝ,restriction θ z = circleCover ∘ e) ∧
      IsCoveringMap (restriction θ z) ∧ SimplyConnectedSpace (Leaf θ z) := by
  let e := infiniteModel θ hz hθ
  have he : restriction θ z = circleCover ∘ e.symm := by
    funext v
    obtain ⟨s,rfl⟩ := e.surjective v
    rw [comp_apply,e.symm_apply_apply]
    exact param_over θ z s
  let := e.symm.contractibleSpace
  exact ⟨⟨e.symm,he⟩,he.symm ▸ circleCover_covering.comp_homeomorph e.symm,inferInstance⟩

end ANNS.AlgebraicTopology.CircleSuspension
