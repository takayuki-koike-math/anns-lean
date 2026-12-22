module

public import ANNSUeda.Suspension.PeriodicGerm

/-! # ANNS IV.7. Concrete examples with trivial normal line and positive finite type. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open SmoothCurve

def tangentMap (a : ℂ) (n : ℕ) (z : ℂ) := z + a * z^(n+1)

theorem tangent_deriv (a : ℂ) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (tangentMap a n) 1 0 := by
  have h := (hasDerivAt_id' (0:ℂ)).add (((hasDerivAt_id' (0:ℂ)).pow (n+1)).const_mul a)
  simp only [Nat.add_sub_cancel,zero_pow hn.ne',mul_zero,zero_mul,add_zero] at h
  exact h

theorem tangent_not_id {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    ¬ tangentMap a n =ᶠ[𝓝 0] id := by
  intro he
  obtain ⟨z,hz,hz'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := (0:ℂ)))).exists
  exact (mul_ne_zero ha (pow_ne_zero (n+1) (show z ≠ 0 from hz')))
    (add_left_cancel (show z + a * z^(n+1) = z + 0 from hz.trans (add_zero z).symm))

theorem tangent_represented (a : ℂ) {n : ℕ} (hn : 0 < n) :
    ∃ g : Germ, (g.e : ℂ → ℂ) = tangentMap a n := by
  apply Germ.represents
  · exact analyticAt_id.add (analyticAt_const.mul (analyticAt_id.pow _))
  · simp [tangentMap]
  exact (tangent_deriv a hn).deriv.trans_ne one_ne_zero

def tangentData (τ : ℂ) (ht : 0 < τ.im) (a : ℂ) {n : ℕ} (hn : 0 < n) : Data :=
  ⟨τ,ht,(tangent_represented a hn).choose⟩

theorem tangent_value (τ : ℂ) (ht : 0 < τ.im) (a : ℂ) {n : ℕ} (hn : 0 < n) :
    ((tangentData τ ht a hn).f : ℂ → ℂ) = tangentMap a n :=
  (tangent_represented a hn).choose_spec

theorem tangent_unit (τ : ℂ) (ht : 0 < τ.im) (a : ℂ) {n : ℕ} (hn : 0 < n) :
    (tangentData τ ht a hn).μ = 1 := by
  change deriv _ _ = _
  rw [tangent_value τ ht a hn]
  exact (tangent_deriv a hn).deriv

theorem tangent_finite (τ : ℂ) (ht : 0 < τ.im) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    let S := tangentData τ ht a hn
    NormalPower S.smooth S.compact 1 ∧ ∃! m, FiniteType S.center m := by
  let S := tangentData τ ht a hn
  have hm : S.μ ^ 1 = 1 := by rw [pow_one];exact tangent_unit τ ht a hn
  refine ⟨S.power (S.root_unit one_pos hm) hm,S.finite_type_of_iterate one_pos hm ?_⟩
  rw [iterate_one,tangent_value τ ht a hn]
  exact tangent_not_id ha n

end
end ANNS.ChapterIV.Suspension
