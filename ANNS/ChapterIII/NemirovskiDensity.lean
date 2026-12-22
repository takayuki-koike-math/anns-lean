module

public import ANNS.ChapterIII.NemirovskiForms
public import ANNS.ChapterIII.NemirovskiDivision

/-! # ANNS III.2.191. The coordinate densities of a squared complex Hessian and its tangential term in Hermitian volume. -/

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

def mass (h : SmoothReal A ψ) (y : X) : ℝ :=
  (value g (Hodge.part .hol (fluxForm P h)) y).re

def traceMass (h : SmoothReal A ψ) (y : X) : ℝ :=
  mass P g (h.comp Real.contDiff_exp) y / Real.exp (ψ y)^2 - mass P g h y

theorem mass_continuous : Continuous (mass P g h) :=
  Complex.continuous_re.comp (value_continuous g _)

include he hw in
theorem mass_chart :
    factor g e w * mass P g h (e.symm w) = 8 * monge (ψ ∘ e.symm) w := by
  obtain ⟨i,hi⟩ := P.cover (e.symm w)
  let a : P.Inside ⊤ := ⟨P.display ⟨2,e⟩ he (P.localFrame i),le_top⟩
  have hz : w ∈ a.val.domain := ⟨hw,e.map_target hw,hi⟩
  let f := (complex_smooth P h).read a
  have h₁ : hessian f.val w = matrix (ψ ∘ e.symm) w := by
    ext j k : 1
    exact levi_congr (read_germ P h a hz) _ _
  have p := cancel_volume g (Hodge.part .hol (fluxForm P h)) a hz
  change (factor g e w : ℂ) * value g (Hodge.part .hol (fluxForm P h)) (e.symm w) =
    2^2 * density 2 (evaluate a.val.domain w (onForms a.val.domain .hol (flux f))) at p
  erw [flux_density f hz,h₁] at p
  have u := congrArg Complex.re p
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,pow_two] at u
  unfold mass monge
  linear_combination u

include he hw in
theorem trace_chart :
    factor g e w * traceMass P g h (e.symm w) = 8 * tangential (ψ ∘ e.symm) w := by
  rw [traceMass,mul_sub,← mul_div_assoc,mass_chart P g _ he hw,mass_chart P g _ he hw,
    tangential_exp ((h he _ hw).of_le (by simp))]
  change _ * monge (Real.exp ∘ ψ ∘ e.symm) w / Real.exp (ψ (e.symm w)) ^ 2 -
    _ = _ * (monge (Real.exp ∘ ψ ∘ e.symm) w / Real.exp (ψ (e.symm w)) ^ 2 - _)
  ring

end ANNS.ChapterIII.Nemirovski

