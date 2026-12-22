module

public import ANNSUedaBridge.KernelNonHausdorff

/-! # ANNS IV.6.13. The three applications of the exponential comparison on compact curves. -/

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

open Line.GlobalJet

variable [T2Space X] (hc : IsCompact C)

variable (hr : ReducedAnalyticCurve C) {J : Type} {Ω : Set X}
    {A : System C J Ω} (ha : A.Order 1)
include hc hr ha

theorem corollary_6_13_i (hs : FiniteDimensional ℂ (convergent C).HOne)
    (h : Line.FPLB C) : ∃ n,Injective (restrictionH C n) :=
  (finite_injective hc (Line.GlobalJet.finite hr hc ha) hs).mp h

theorem triviality_test (hs : FiniteDimensional ℂ (convergent C).HOne)
    (h : Line.FPLB C) :
    ∃ n,∀ B : Atlas C,B.line.JetTrivial C n ↔ B.line.TrivialNear C := by
  obtain ⟨n,hn⟩ := finite_test hc (Line.GlobalJet.finite hr hc ha) hs h
  exact ⟨n,fun B => (restriction_one B).symm.trans ((hn B.classOf).trans B.class_eq_one)⟩

omit ha in
theorem corollary_6_13_ii (hs : ¬ FiniteDimensional ℂ (convergent C).HOne)
    (hfin : ∀ n,FiniteDimensional ℂ (jets C n).HOne) (n : ℕ) :
    ∃ L : Picard C,L ≠ 1 ∧ restrictionH C n L = 1 :=
  infinite_test hc (rigid_curve hr hc) hs n (hfin n)

variable [TopologicalSpace (convergent C).HOne] [IsTopologicalAddGroup (convergent C).HOne]
    [∀ n,TopologicalSpace (jets C n).HOne] [∀ n,T2Space (jets C n).HOne]

theorem corollary_6_13_iii (h : ∀ n,Continuous (restriction C n))
    (hn : ¬ T2Space (convergent C).HOne) :
    ¬ Line.FPLB C ∧ ∃ L : Picard C,L ≠ 1 ∧ rho C L = 1 := by
  have h0 (n : ℕ) : IsClosed ((restriction C n).ker : Set (convergent C).HOne) :=
    isClosed_eq (h n) (continuous_const (y := 0))
  exact ⟨nonhausdorff_failure hc (Line.GlobalJet.finite hr hc ha) h0 hn,
    nonhausdorff_line hc (Line.GlobalJet.finite hr hc ha) h0 hn⟩

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
