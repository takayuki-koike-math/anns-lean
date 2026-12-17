module

public import ANNS.ChapterIII.LineIndependence

/-! # ANNS III.2.23. Formula (151) in a holomorphic frame -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

def logLength (a : L.Display) : Scalar a.domain :=
  ofSmooth (fun z ↦ (Real.log (h.lengthSq a (a.e.symm z)) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (fun _ hz ↦
      ((h.smooth_lengthSq a).contDiffAt (a.domain.isOpen.mem_nhds hz) |>.log
        (h.lengthSq_pos a (a.from_domain hz)).ne').contDiffWithinAt))

theorem logLength_eq : h.logLength a = -h.φ a := by
  apply scalar_ext
  intro z hz
  change (h.logLength a).val z = -(h.φ a).val z
  rw [logLength,(ofSmooth_eq _ _ hz).eq_of_nhds,h.phi_apply a ⟨z,hz⟩,weight]
  simp

theorem formula_151 : Complex.I • h.lineTheta a =
    (-Complex.I) • onForms a.domain .hol (onForms a.domain .anti
      (Connection.scalar a.domain (h.logLength a))) := by
  rw [h.logLength_eq a,map_neg,map_neg,map_neg]
  simp only [_root_.neg_smul,smul_neg,neg_neg]
  exact h.formula_149_I a

theorem curvature_hessian {z : H a.dim} (hz : z ∈ a.domain) :
    evaluate a.domain z (Complex.I • h.lineTheta a) =
      ppForm OneOne.singleRow (Levi.hessian (h.φ a).val z) := by
  rw [h.formula_149_I]
  exact iddbar_form (h.φ a) hz

theorem curvature_of_weight {z : H a.dim} (hz : z ∈ a.domain)
    (f : H a.dim → ℝ)
    (hf : ∀ᶠ w in 𝓝 z, h.weight a (a.e.symm w) = f w) :
    evaluate a.domain z (Complex.I • h.lineTheta a) =
      ppForm OneOne.singleRow (Levi.hessian (fun w ↦ (f w : ℂ)) z) := by
  rw [h.curvature_hessian a hz]
  apply congrArg
  apply Matrix.ext
  intro i j
  apply Levi.levi_congr (f := (h.φ a).val) (g := fun w ↦ (f w : ℂ))
  filter_upwards [a.domain.isOpen.eventually_mem hz,hf] with w hw he
  rw [h.phi_apply a ⟨w,hw⟩,he]

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
