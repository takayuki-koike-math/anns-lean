module

public import ANNS.ChapterIII.TangentWinding

/-! # ANNS v1.2 p.517, III.2.178. Measuring a real vector field by the winding of its directions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 720000

open Set Filter unitInterval ANNS.AlgebraicTopology
open scoped Topology Classical Real ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.TangentIndex


/-- The positively oriented little circle in a complex coordinate. -/
def around (a : ℂ) (r : ℝ) (t : I) : ℂ := a + r * (circleCover t : ℂ)

theorem cover_continuous : Continuous circleCover :=
  circleCover_covering.continuous

theorem around_continuous (a : ℂ) (r : ℝ) : Continuous (around a r) :=
  continuous_const.add (continuous_const.mul
    (continuous_subtypeVal.comp (cover_continuous.comp continuous_subtypeVal)))

theorem around_one (a : ℂ) (r : ℝ) : around a r 1 = around a r 0 := by
  simp [around,circleCover]

theorem around_dist (a : ℂ) {r : ℝ} (hr : 0 < r) (t : I) : dist (around a r t) a = r := by
  rw [dist_eq_norm,around,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]

theorem around_ne (a : ℂ) {r : ℝ} (hr : 0 < r) (t : I) : around a r t ≠ a :=
  dist_pos.mp (by rwa [around_dist a hr t])

def OnCircle (F : ℂ → ℂ) (a : ℂ) (r : ℝ) (n : ℤ) : Prop :=
  (∀ t, F (around a r t) ≠ 0) ∧
    ∃ γ : Path (1 : Circle) 1,
      (∀ t, γ t = direction (F (around a r t)) / direction (F (around a r 0))) ∧
      winding (loopClass γ) = n

/-- For every sufficiently small positive radius, the normalized vector is a loop
whose image under the winding isomorphism of I.7.5 is the given integer. -/
def HasIndex (F : ℂ → ℂ) (a : ℂ) (n : ℤ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), OnCircle F a r n

theorem HasIndex.unique {F : ℂ → ℂ} {a : ℂ} {m n : ℤ}
    (hm : HasIndex F a m) (hn : HasIndex F a n) : m = n := by
  obtain ⟨r,⟨_,γ,e,h⟩,_,γ',e',h'⟩ := (Eventually.and hm hn).exists
  have he : γ = γ' := Path.ext (funext fun t ↦ (e t).trans (e' t).symm)
  rw [← h,← h',he]

theorem of_lift {F : ℂ → ℂ} {a : ℂ} {r : ℝ} {n : ℤ}
    (hne : ∀ t, F (around a r t) ≠ 0)
    (l : C(I,ℝ)) (h0 : l 0 = 0) (h1 : l 1 = (n:ℝ))
    (hl : ∀ t, circleCover (l t) = direction (F (around a r t)) /
      direction (F (around a r 0))) : OnCircle F a r n := by
  let γ : Path (1 : Circle) 1 := {
    toFun := circleCover ∘ l
    continuous_toFun := cover_continuous.comp l.continuous
    source' := by rw [Function.comp_apply,h0,circleCover_zero]
    target' := by rw [Function.comp_apply,h1,circleCover,Circle.exp_two_pi_mul_int] }
  exact ⟨hne,γ,hl,winding_eq_of_lift γ l n rfl h0 h1⟩

end ANNS.ChapterIII.ComplexGeometry.TangentIndex
