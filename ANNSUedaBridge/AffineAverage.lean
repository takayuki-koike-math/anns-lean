module

public import ANNSUedaBridge.AffineSize

/-! # ANNS V.4.10. Strictness and bounded error of a finite average. -/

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

open Plurisubharmonic Plurisubharmonic.Strict Calculus
open scoped ComplexOrder
variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y} {f g : Y → ℝ}

theorem average {I : Type} [Fintype I] [Nonempty I] {a : I → Y → ℝ} {b : I → ℝ}
    (h : ∀ i y, Mild B (a i) y) (k : ∀ y, ∃ i, (read B (a i) y).PosDef)
    (hb : ∀ i y, p.ψ y ≤ a i y ∧ a i y ≤ p.ψ y + b i) :
    ∃ f : Y → ℝ, B.RealCOn ∞ f univ ∧ B.StrictPshOn (Plane.ofReal f) univ ∧
      ∃ C : ℝ, ∀ y, p.ψ y ≤ f y ∧ f y ≤ p.ψ y + C := by
  let d : ℝ := Fintype.card I
  have hd : 0 < d := by unfold d; exact_mod_cast Fintype.card_pos
  let f := ∑ i, a i
  have H (y) : Mild B f y := Mild.sum Finset.univ (fun i => h i y)
  refine ⟨d⁻¹ • f,fun y _ => (H y).smooth.const_smul d⁻¹,?_,d⁻¹ * ∑ i, b i,?_⟩
  · intro y _
    obtain ⟨i,hi⟩ := k y
    have hs : (read B f y).PosDef := strict_sum (fun j => h j y) i hi
    have ht : ContDiffAt ℝ 2 (d⁻¹ • (f ∘ (B.chart y).e.symm)) ((B.chart y).e y) :=
      (H y).c2.const_smul d⁻¹
    apply (strict_iff_at ht).mpr
    rw [matrix_smul (H y).c2]
    exact hs.smul (inv_pos.mpr hd)
  intro y
  change p.ψ y ≤ d⁻¹ * f y ∧ d⁻¹ * f y ≤ _
  have h₁ : (∑ _ : I, p.ψ y) ≤ ∑ i, a i y :=
    Finset.sum_le_sum (fun i _ => (hb i y).1)
  have h₂ : (∑ i, a i y) ≤ ∑ i, (p.ψ y + b i) :=
    Finset.sum_le_sum (fun i _ => (hb i y).2)
  rw [Finset.sum_add_distrib] at h₂
  have e : (∑ _ : I, p.ψ y) = d * p.ψ y := by simp [d]
  rw [e] at h₁ h₂
  rw [show f y = ∑ i, a i y from Finset.sum_apply _ _ _]
  refine ⟨(le_inv_mul_iff₀ hd).mpr h₁,?_⟩
  apply (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr hd).le).trans
  rw [mul_add,inv_mul_cancel_left₀ hd.ne']

theorem Gauge.bound_preserves [T2Space X] [CompactSpace X] (p : Gauge D)
    {C : ℝ} (h : ∀ y, p.ψ y ≤ f y ∧ f y ≤ p.ψ y + C) : FirstOrder D f := by
  obtain ⟨S⟩ := D.panels
  obtain ⟨d,hd,e⟩ := p.scale S
  let r := d + |C|
  have hr : 0 < r := by unfold r;positivity
  refine ⟨S,2*r,by positivity,2,by norm_num,fun i z hz => ?_⟩
  let w := D.w (S.tag i) z
  have ha : |p.ψ z - ‖w‖| ≤ d := (e i z hz).1
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨l,k⟩ := h z
  have hc : |f z - ‖w‖| ≤ r := by
    unfold r
    rw [abs_le]
    constructor <;> linarith [le_abs_self C,abs_nonneg C]
  change 2*r ≤ f z ∨ 2*r ≤ ‖w‖ → w ≠ 0 ∧ ‖w⁻¹‖⁻¹ / 2 ≤ f z ∧ f z ≤ 2 * ‖w⁻¹‖⁻¹
  rw [norm_inv,inv_inv,← norm_pos_iff]
  obtain ⟨l',k'⟩ := abs_le.mp hc
  rintro (h'|h') <;> constructor <;> first | linarith | constructor <;> linarith

end
end ANNS.ChapterV.Affine
