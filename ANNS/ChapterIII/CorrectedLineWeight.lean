module

public import ANNS.ChapterIII.ExactRealCurvature
public import ANNS.ChapterIII.AtlasPluriharmonicSplit
public import ANNS.ChapterIII.LineHessian

/-! # ANNS III.2.131. The corrected weights are pluriharmonic with the Chern normalization of (149) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


namespace Flatness
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 290000

variable [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1} (h : L.Metric)

variable (a : L.Display) (f : Sections A ⊤ 0 0)

/-- Weight of h exp(2π f) in the chosen frame. -/
def adjusted (x : X) : ℝ := h.weight a x - 2 * Real.pi * (valueFunction f x).re

def cf : Scalar a.domain := coefficientFunction f (sameChart a)

def field : Scalar a.domain := h.φ a - (2 * (Real.pi : ℂ)) • cf a f

theorem field_value (hr : bar f = f) {z : H a.dim} (hz : z ∈ a.domain) :
    (field h a f).val z = (adjusted h a f (a.e.symm z) : ℂ) := by
  change (h.φ a).val z - (2 * (Real.pi : ℂ)) * (coefficientFunction f (sameChart a)).val z = _
  rw [h.phi_apply a ⟨z,hz⟩,adjusted,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,real_value f hr]
  exact congrArg (fun w ↦ (h.weight a (a.e.symm z) : ℂ) - (2 * (Real.pi : ℂ)) * w)
    (value_coordinates f (sameChart a) hz).symm

theorem scale_cancel {E : Type} [AddCommGroup E] [Module ℂ E] {w z : E}
    (e : chernScale • w = Complex.I • z) : w = (2 * (Real.pi : ℂ)) • z := by
  have hn : 2 * (Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hz : chernScale ≠ 0 := div_ne_zero Complex.I_ne_zero hn
  apply smul_right_injective E hz
  dsimp only
  rw [e,smul_smul,chernScale,div_mul_cancel₀ _ hn]

theorem field_zero (e : curvature h = Complex.I • hessian f) :
    onForms a.domain .hol (onForms a.domain .anti (Connection.scalar a.domain (field h a f))) = 0 := by
  have eq := (curvature_local h a).symm
  change chernScale • h.lineTheta a = coeff (sameChart a) le_top (curvature h) at eq
  rw [e,map_smul,hessian,LinearMap.comp_apply,coeff_hol,coeff_anti,
    ← function_column] at eq
  rw [field,map_sub,map_smul,map_sub,map_smul,map_sub,map_smul]
  exact sub_eq_zero.mpr ((h.lineTheta_partial a).symm.trans (scale_cancel (E := Local a.domain)
    (w := h.lineTheta a) (z := onForms a.domain .hol (onForms a.domain .anti
      (Connection.scalar a.domain (cf a f)))) eq))

theorem pluri_weight (hr : bar f = f) (e : curvature h = Complex.I • hessian f) :
    A.PluriharmonicOn (fun x ↦ (adjusted h a f x : ℂ)) a.base := by
  intro x hx
  apply (Atlas.pluri_iff a.admitted (a.source hx)).mpr
  have hp := (Pluriharmonic.forms_iff (field h a f) (a.to_domain hx)).mpr
    (congrArg (Bidegree.evaluate a.domain (a.e x)) (field_zero h a f e) |>.trans (map_zero _))
  exact hp.congr ((a.domain.isOpen.eventually_mem (a.to_domain hx)).mono fun _ hz ↦
    field_value h a f hr hz)

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
