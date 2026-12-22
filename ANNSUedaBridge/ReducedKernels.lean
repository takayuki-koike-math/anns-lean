module

public import ANNSUedaBridge.StableQuotient

/-! # ANNS IV.6.13. The separated and non-Hausdorff tests in degree one. -/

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


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Grauert Oka.Stein Oka.Grauert.Serre
open ANNS.ChapterIV.GermCohomology Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

open scoped Center.Layer Line.GlobalJet

open AnalyticPicard AnalyticGerm FormalCoefficient
variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

theorem proposition_2_30_ii (hs : ¬ FiniteDimensional ℂ (convergent C).HOne)
    (n : ℕ) : ∃ x : (convergent C).HOne,x ≠ 0 ∧ restriction C n x = 0 :=
  finite_codomain_kernel hs (reduced_finiteHOne hr hc n)

theorem all_zero_iff_of_fplb (hf : Line.FPLB C) (x : (convergent C).HOne) :
    (∀ n,restriction C n x = 0) ↔ x = 0 := by
  rw [← mem_Kfor,(fplb_iff hr hc).mp hf]
  rfl

variable [TopologicalSpace (convergent C).HOne] [IsTopologicalAddGroup (convergent C).HOne]
    (h : ∀ n,IsClosed ((restriction C n).ker : Set (convergent C).HOne))
    (hn : ¬ T2Space (convergent C).HOne)
include h hn

theorem failure_of_closed_kernels :
    ¬ Line.FPLB C ∧ ∃ L : Picard C,L ≠ 1 ∧ rho C L = 1 :=
  ⟨nonhausdorff_failure hc (reduced_finiteHZero hr hc) h hn,
    nonhausdorff_line hc (reduced_finiteHZero hr hc) h hn⟩

theorem single_counterexample :
    ∃ B : Atlas C,¬ B.line.TrivialNear C ∧ B.line.formalClass B.covers = 1 ∧
      ∀ n,B.line.JetTrivial C n :=
  nonhausdorff_atlas hc (reduced_finiteHZero hr hc) h hn

end Center

end
end ANNS.ChapterIV.SmoothCurve
