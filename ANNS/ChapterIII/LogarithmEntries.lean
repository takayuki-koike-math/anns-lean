module

public import ANNS.ChapterIII.RealFunctionForms
public import ANNS.ChapterIII.LogarithmPrimitive

/-! # ANNS III.2.22. A holomorphic logarithm read in any admitted chart -/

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

open Bidegree.WithFrame.Connection

variable {P} {f : X → ℂ}

def GoodOn (_P : Presentation A V r) (U : Opens X) (f : X → ℂ) : Prop :=
  ∀ x ∈ U, A.Good f x

namespace GoodOn

variable (hf : P.GoodOn U f)

include hf in
theorem analytic (a : P.Inside U) :
    AnalyticOnNhd ℂ (f ∘ a.val.e.symm) a.val.domain :=
  fun _ hz ↦ a.val.analytic hz (hf _ (a.property (a.val.from_domain hz)))

include hf in
theorem smooth : P.SmoothOn U f :=
  fun a z hz ↦ ((hf.analytic a z hz).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

include hf in
theorem real : P.SmoothReal U (fun x ↦ (f x).re) :=
  fun a ↦ Complex.reCLM.contDiff.comp_contDiffOn (hf.smooth a)

theorem analytic_read (a : P.Inside U) :
    AnalyticOnNhd ℂ (hf.smooth.read a).val a.val.domain :=
  fun z hz ↦ (hf.analytic a z hz).congr (ofSmooth_eq _ (hf.smooth a) hz).symm

theorem real_read (a : P.Inside U) :
    hf.real.complex.read a = realPart (hf.smooth.read a) := by
  apply scalar_ext
  intro z hz
  rw [hf.real.complex.read_eq _ hz,realPart_value,hf.smooth.read_eq _ hz]

end GoodOn

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
