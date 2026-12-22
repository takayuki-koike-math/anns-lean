module

public import ANNSUedaBridge.AffineOneEquation
public import ANNS.ChapterIII.StrictGermPerturb
public import ANNS.ChapterIII.ExhaustionBall
public import ANNS.ChapterIII.StrictAtlas

/-! # ANNS V.4.10. A strict psh maximum on a hypersurface forces dimension at most one. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open AnalyticGeometry.Exhaustion Plurisubharmonic Plurisubharmonic.Strict

theorem strict_fiber_bound {z : H n} {f : H n → ℂ} (h : AnalyticAt ℂ f z)
    {u : H n → WithBot ℝ} (hu : StrictAt u z) (hf : u z ≠ ⊥)
    (hm : ∀ᶠ w in 𝓝 z, f w = f z → u w ≤ u z) : n ≤ 1 := by
  let Z := {w | f w = f z}
  have ha : Oka.Second.AnalyticSetAt Z z :=
    ⟨1,fun _ w => f w - f z,fun _ => h.sub analyticAt_const,
      Eventually.of_forall fun _ => ⟨fun e _ => sub_eq_zero.mpr e,
        fun e => sub_eq_zero.mp (e 0)⟩⟩
  obtain ⟨V,ho,hz,δ,hδ,hp⟩ := hu.perturb
    (((distance_smooth z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt (x := z))
  let t := -(δ/2)
  have ht : t < 0 := neg_neg_of_pos (half_pos hδ)
  let v := shift u (t • distanceSq z)
  have hv : Psh V v := hp t (by rw [abs_of_neg ht];unfold t;linarith)
  have he : v z = u z := by simp [v,shift_apply,(distance_zero z z).mpr rfl]
  have ha' (w) (hw : u w ≤ u z) (hne : w ≠ z) : v w < u z := by
    have hq : 0 < distanceSq z w := FubiniStudy.sq_pos (sub_ne_zero.mpr hne)
    obtain ⟨a,ea⟩ := WithBot.ne_bot_iff_exists.mp hf
    change u w + ↑(t * distanceSq z w) < _
    apply lt_of_le_of_lt (add_le_add hw (le_refl (↑(t * distanceSq z w) : WithBot ℝ)))
    rw [← ea,← WithBot.coe_add,WithBot.coe_lt_coe]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos ht hq)
  have hn : ∀ᶠ w in 𝓝 z, w ∈ Z → v w ≤ v z := by
    filter_upwards [hm] with w hw hw'
    rcases eq_or_ne w z with rfl|e
    · exact le_rfl
    exact (ha' w (hw hw') e).le.trans_eq he.symm
  apply single_bound h
  filter_upwards [hm,Maximum.analytic_germ ha ho hz hv hn] with w hw e h'
  exact by_contra fun hne => (ha' w (hw h') hne).ne ((e h').trans he)

theorem strict_bound {x : X} {f : X → ℂ} (h : A.Good f x)
    {u : X → WithBot ℝ} (hu : A.StrictPshAt u x) (hf : u x ≠ ⊥)
    (hm : ∀ᶠ w in 𝓝 x, f w = f x → u w ≤ u x) : (A.chart x).dim ≤ 1 := by
  let e := (A.chart x).e
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e x) := h
  apply strict_fiber_bound ha (u := u ∘ e.symm) hu
  · rwa [comp_apply,e.left_inv (A.mem x)]
  filter_upwards [(e.tendsto_symm (A.mem x)).eventually hm] with w hw
  simp only [comp_apply,e.left_inv (A.mem x)]
  exact hw

end
end ANNS.ChapterV.Affine
