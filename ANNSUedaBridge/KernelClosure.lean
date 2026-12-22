module

public import ANNSUedaBridge.KernelInfinite

/-! # ANNS IV.6.13. The closure of zero lies in the formal kernel. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard


variable [TopologicalSpace (convergent C).HOne]

/-- This uses only the necessary one-sided inclusion for the formal kernel. -/
theorem in_Kfor (h : ∀ n, IsClosed ((restriction C n).ker : Set (convergent C).HOne)) :
    closure ({0} : Set (convergent C).HOne) ⊆ (Kfor C : Set (convergent C).HOne) := by
  intro x hx
  apply (mem_Kfor x).mpr
  intro n
  exact closure_minimal (singleton_subset_iff.mpr ((restriction C n).ker.zero_mem)) (h n) hx

theorem closure_lands [∀ n,TopologicalSpace (jets C n).HOne] [∀ n,T2Space (jets C n).HOne]
    (h : ∀ n,Continuous (restriction C n)) :
    closure ({0} : Set (convergent C).HOne) ⊆ (Kfor C : Set (convergent C).HOne) :=
  in_Kfor (fun n => isClosed_eq (h n) (continuous_const (y := 0)))

variable [IsTopologicalAddGroup (convergent C).HOne]

theorem nonzero_formal (h : ∀ n, IsClosed ((restriction C n).ker : Set (convergent C).HOne))
    (hn : ¬ T2Space (convergent C).HOne) :
    ∃ x ∈ Kfor C,x ≠ 0 := by
  by_contra! h0
  apply hn
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed]
  apply isClosed_of_closure_subset
  intro x hx
  exact h0 x (in_Kfor h hx)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
