module

public import ANNS.ChapterIII.ScalarZeroSection
public import ANNS.ChapterIII.RealScalarDoubleLemma

/-! # ANNS III.2.125. Real-valued global function with the prescribed imaginary complex Hessian -/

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


theorem represents_function (v : Sections A ⊤ 0 0) (hr : bar v = v) :
    ∃ f : X → ℝ, ∃ hf : (line A).SmoothOn ⊤ (fun x ↦ (f x : ℂ)),
      ∀ a : (line A).Display,
        coeff a le_top v = Connection.scalar a.domain (hf.read ⟨a,le_top⟩) := by
  let f : X → ℝ := fun x ↦ (valueFunction v x).re
  have e : (fun x ↦ (f x : ℂ)) = valueFunction v := funext (real_value v hr)
  have hf : (line A).SmoothOn ⊤ (fun x ↦ (f x : ℂ)) := by rw [e]; exact value_smooth v
  refine ⟨f,hf,fun a ↦ ?_⟩
  rw [← function_column]
  apply congrArg
  apply scalar_ext
  intro z hz
  rw [hf.read_eq ⟨a,le_top⟩ hz]
  exact (value_coordinates v a hz).symm.trans (congrFun e _).symm

variable [T2Space X] [CompactSpace X]

/-- On every display the same real function gives the prescribed scalar
form. Here the coefficient of i is one, with no dᶜ normalization. -/
theorem real_function_potential (hg : g.Kahler) {w : Sections A ⊤ 1 1}
    (hw : Exact w) (hr : bar w = w) :
    ∃ f : X → ℝ, ∃ hf : (line A).SmoothOn ⊤ (fun x ↦ (f x : ℂ)),
      ∀ a : (line A).Display, coeff a le_top w = Complex.I •
        onForms a.domain .hol (onForms a.domain .anti
          (Connection.scalar a.domain (hf.read ⟨a,le_top⟩))) := by
  obtain ⟨v,hv,rfl⟩ := lemma_2_125_real g hg hw hr
  obtain ⟨f,hf,e⟩ := represents_function v hv
  refine ⟨f,hf,fun a ↦ ?_⟩
  rw [map_smul,hessian,LinearMap.comp_apply,coeff_hol,coeff_anti,e]

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
