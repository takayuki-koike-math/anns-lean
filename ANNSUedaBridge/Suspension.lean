module

public import ANNSUedaBridge.LittleO
public import ANNSUeda.Suspension.TangentExample

/-! # ANNS IV.7 and V.4.6. Existence and constancy on the suspension of a nonperiodic germ. -/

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
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV


namespace Data

variable (S : Data)

/-- Conclusions used for a nonperiodic suspension. The upper threshold
works for all local defining equations. At twice the type the coefficient
extends smoothly across the compact curve and is one there. -/
structure UedaAt (m : ℕ) : Prop where
  finite : FiniteType S.center m
  existence : ∀ a : ℝ,(m:ℝ) < a → ∃ (V : Set S.Surface) (φ : S.Surface → ℝ),
    IsOpen V ∧ S.center ⊆ V ∧ Strong (V \ S.center) φ ∧
    ChapterV.Surface.SmoothFactor S.center a φ ∧ Transverse S.center a φ
  normalized : ∃ (V : Set S.Surface) (φ : S.Surface → ℝ),
    IsOpen V ∧ S.center ⊆ V ∧ Strong (V \ S.center) φ ∧ NormalizedAt S.center m φ
  constancy : ∀ b : ℝ,0 < b → b < (m:ℝ) → ∀ u : S.Surface → ℝ,PshGerm S.center u →
    LocalBelow S.center b u → ∃ (V : Set S.Surface) (M : ℝ),
      IsOpen V ∧ S.center ⊆ V ∧ ∀ x ∈ V \ S.center,u x = M

theorem ueda_of_finite {m : ℕ} (hf : FiniteType S.center m) : S.UedaAt m :=
  ⟨hf,fun _ => theorem_4_6_factor S.smooth S.compact S.connected hf,
    theorem_4_6_normalized S.smooth S.compact S.connected hf,
    fun _ hb hl _ => theorem_4_6_local S.smooth S.compact S.connected hf hb hl⟩

theorem ueda_of_iterate {k : ℕ} (hk : 0 < k) (he : S.μ ^ k = 1)
    (hn : ¬ ((S.f : ℂ → ℂ)^[k]) =ᶠ[𝓝 0] id) :
    NormalPower S.smooth S.compact k ∧ ∃! m, S.UedaAt m := by
  obtain ⟨m,hf,hu⟩ := S.finite_type_of_iterate hk he hn
  exact ⟨S.power (S.root_unit hk he) he,m,S.ueda_of_finite hf,fun _ hm => hu _ hm.finite⟩

theorem ueda_nonperiodic (he : IsOfFinOrder S.μ) (hn : ¬ S.germ.Periodic) :
    ∃! m, S.UedaAt m := by
  obtain ⟨m,hf,hu⟩ := S.finite_type he hn
  exact ⟨m,S.ueda_of_finite hf,fun _ hm => hu _ hm.finite⟩

end Data

theorem suspension_of_analytic (τ : ℂ) (ht : 0 < τ.im) {f : ℂ → ℂ}
    (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0) {k : ℕ} (hk : 0 < k)
    (he : deriv f 0 ^ k = 1) (hn : ¬ (f^[k]) =ᶠ[𝓝 0] id) :
    ∃ S : Data,S.τ = τ ∧ (S.f : ℂ → ℂ) = f ∧
      NormalPower S.smooth S.compact k ∧ ∃! m,S.UedaAt m := by
  have hne : deriv f 0 ≠ 0 := by
    intro h
    rw [h,zero_pow hk.ne'] at he
    exact zero_ne_one he
  obtain ⟨G,rfl⟩ := Germ.represents ha hz hne
  let S : Data := ⟨τ,ht,G⟩
  exact ⟨S,rfl,rfl,S.ueda_of_iterate hk he hn⟩

theorem tangent_ueda (τ : ℂ) (ht : 0 < τ.im) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    let S := tangentData τ ht a hn
    NormalPower S.smooth S.compact 1 ∧ ∃! m, S.UedaAt m := by
  obtain ⟨h,m,hf,hu⟩ := tangent_finite τ ht ha hn
  exact ⟨h,m,(tangentData τ ht a hn).ueda_of_finite hf,fun _ hm => hu _ hm.finite⟩

end
end ANNS.ChapterIV.Suspension
