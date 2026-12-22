module

public import ANNS.ChapterIII.NemirovskiStokes

/-! # ANNS III.2.191. The division and positivity hypotheses for the two densities in Hermitian volume. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2620000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5300
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold Bundle
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection OneOne Levi
open scoped ComplexOrder ComplexConjugate TensorProduct
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {r n : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r) {b : A.Pure 2} (g : Fundamental.Metric b)
variable {ψ : X → ℝ} {c : OpenPartialHomeomorph X (H n)} {z : H n}
variable {K : Set X} {a : ℝ}
open Hodge MeasureTheory HodgeVolume
variable (h : SmoothReal A ψ)
variable {e : OpenPartialHomeomorph X (H 2)} {w : H 2}
variable (he : A.Admits ⟨2,e⟩) (hw : w ∈ e.target)
open Plurisubharmonic.Strict

open Hypersurface Defining

include he in
theorem trace_division {M : Set (H 2)} (hx : x ∈ e.source)
    (d : Defines M ⊤ (ψ ∘ e.symm) (e x)) (f : LeviFlat M) :
    ∃ v : X → ℝ, ContinuousAt v x ∧ ∀ᶠ y in 𝓝 x, traceMass P g h y = v y * ψ y := by
  obtain ⟨u,hu,t⟩ := tangential_divide d f
  have c : ContinuousAt u (e x) := hu.self_of_nhds.continuousAt
  have p := (factor_smooth g he).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨fun y => 8 * u (e y) / factor g e (e y),
    (continuousAt_const.mul (c.comp (e.continuousAt hx))).div (p.comp (e.continuousAt hx))
      (factor_pos g he (e.map_source hx)).ne',?_⟩
  filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).eventually t] with y hy ht
  have a := trace_chart P g h he (e.map_source hy)
  rw [e.left_inv hy,ht,Function.comp_apply,e.left_inv hy] at a
  rw [div_mul_eq_mul_div,eq_div_iff (factor_pos g he (e.map_source hy)).ne',mul_comm,a,mul_assoc]

include he in
theorem density_sign (hx : x ∈ e.source)
    (p : (matrix (ψ ∘ e.symm) (e x)).PosSemidef) :
    0 ≤ mass P g h x ∧ 0 ≤ traceMass P g h x := by
  have u := factor_pos g he (e.map_source hx)
  have h₁ := mass_chart P g h he (e.map_source hx)
  have h₂ := trace_chart P g h he (e.map_source hx)
  rw [e.left_inv hx] at h₁ h₂
  have z := tangential_nonneg ((h he _ (e.map_source hx)).of_le (by simp)) p
  constructor
  · exact nonneg_of_mul_nonneg_right (h₁.symm ▸ mul_nonneg (by norm_num) (monge_nonneg p)) u
  exact nonneg_of_mul_nonneg_right (h₂.symm ▸ mul_nonneg (by norm_num) z) u

include he in
theorem trace_vanish (hx : x ∈ e.source) (d : traceMass P g h x = 0) :
    tangential (ψ ∘ e.symm) (e x) = 0 := by
  have z := trace_chart P g h he (e.map_source hx)
  rw [e.left_inv hx,d,mul_zero] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (by norm_num)

end ANNS.ChapterIII.Nemirovski
