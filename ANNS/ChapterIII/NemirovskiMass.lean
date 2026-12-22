module

public import ANNS.ChapterIII.NemirovskiDensity
public import ANNS.ChapterIII.NemirovskiVanishing

/-! # ANNS III.2.191. Globalising the two-dimensional chain rule without choosing coordinates for the densities. -/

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

theorem SmoothReal.continuous (h : SmoothReal A ψ) : Continuous ψ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let u := (A.chart x).e
  have s : x ∈ u.source := A.mem x
  have c := (h (A.admits_chart x) _ (u.map_source s)).continuousAt.comp (u.continuousAt s)
  apply c.congr_of_eventuallyEq
  filter_upwards [u.open_source.mem_nhds s] with y hy
  exact congrArg ψ (u.left_inv hy).symm

theorem trace_continuous : Continuous (traceMass P g h) :=
  ((mass_continuous P g (h.comp Real.contDiff_exp)).div
    (h.continuous.rexp.pow 2) (fun _ => pow_ne_zero 2 (Real.exp_pos _).ne')).sub
      (mass_continuous P g h)

include he hw in
theorem mass_comp_chart {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    mass P g (h.comp hu) (e.symm w) =
      expression (deriv u) ψ (mass P g h) (traceMass P g h) (e.symm w) := by
  apply mul_left_cancel₀ (factor_pos g he hw).ne'
  rw [mass_chart P g _ he hw]
  change 8 * monge (u ∘ (ψ ∘ e.symm)) w = _
  rw [monge_chain ((h he _ hw).of_le (by simp)) (hu.contDiffAt.of_le (by simp)),expression,
    mul_add (factor g e w),mul_left_comm (factor g e w) _ (mass P g h _),
    mass_chart P g h he hw,mul_left_comm (factor g e w) _ (_ * _),
    mul_left_comm (factor g e w) _ (traceMass P g h _),trace_chart P g h he hw]
  simp only [Function.comp_apply]
  ring

theorem mass_comp {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    mass P g (h.comp hu) = expression (deriv u) ψ (mass P g h) (traceMass P g h) := by
  funext x
  have e := mass_comp_chart P g h (b.admitted x) ((b.coord x).map_source (b.mem x)) hu
  rwa [(b.coord x).left_inv (b.mem x)] at e

theorem mass_profile (a : ℝ) (n : ℕ) :
    mass P g (h.comp (profile_smooth a n)) =
      expression (weight a n) ψ (mass P g h) (traceMass P g h) := by
  rw [mass_comp P g h (profile_smooth a n),profile_deriv]

end ANNS.ChapterIII.Nemirovski

