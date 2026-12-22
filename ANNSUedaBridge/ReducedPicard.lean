module

public import ANNSUedaBridge.ReducedJetFinite

/-! # ANNS IV.6.13. Finite-jet tests and formal separation on a reduced compact curve. -/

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

/-- IV.6.7. The frames in the finite order tests need not be compatible. -/
theorem proposition_6_7 {U : J → Set X} (P : Line U) (hU : C ⊆ ⋃ i,U i) :
    (∀ n,P.JetTrivial C n) ↔ P.formalClass hU = 1 :=
  Line.trivial_of_finite hU (reduced_finiteHZero hr hc)

/-- (307), expressed as an isomorphism onto the subgroup of analytic classes. -/
def corollary_6_12 : Multiplicative (Kfor C) ≃* (rho C).ker :=
  formula_307 hc (reduced_finiteHZero hr hc)

theorem corollary_6_12_apply (x : Multiplicative (Kfor C)) :
    (corollary_6_12 hr hc x).val = Exp hc (Multiplicative.ofAdd x.toAdd.val) :=
  formula_307_apply hc (reduced_finiteHZero hr hc) x

theorem fplb_iff : Line.FPLB C ↔ Kfor C = ⊥ :=
  Logarithmic.fplb_iff_bot hc (reduced_finiteHZero hr hc)

theorem finite_criterion (hs : FiniteDimensional ℂ (convergent C).HOne) :
    Line.FPLB C ↔ ∃ n,Injective (restrictionH C n) :=
  finite_injective hc (reduced_finiteHZero hr hc) hs

theorem corollary_6_13_i (hs : FiniteDimensional ℂ (convergent C).HOne)
    (hf : Line.FPLB C) : ∃ n,Injective (restrictionH C n) :=
  (finite_criterion hr hc hs).mp hf

theorem finite_jet_test (hs : FiniteDimensional ℂ (convergent C).HOne)
    (hf : Line.FPLB C) :
    ∃ n,∀ B : Atlas C,B.line.JetTrivial C n ↔ B.line.TrivialNear C := by
  obtain ⟨n,hn⟩ := finite_test hc (reduced_finiteHZero hr hc) hs hf
  exact ⟨n,fun B => (restriction_one B).symm.trans ((hn B.classOf).trans B.class_eq_one)⟩

/-- No Hausdorff hypothesis is required for this direction. -/
theorem corollary_6_13_ii (hs : ¬ FiniteDimensional ℂ (convergent C).HOne) (n : ℕ) :
    ∃ L : Picard C,L ≠ 1 ∧ restrictionH C n L = 1 :=
  infinite_test hc (rigid_curve hr hc) hs n (reduced_finiteHOne hr hc n)

theorem finite_jet_counterexample (hs : ¬ FiniteDimensional ℂ (convergent C).HOne)
    (n : ℕ) : ∃ B : Atlas C,¬ B.line.TrivialNear C ∧ B.line.JetTrivial C n :=
  infinite_atlas hc (rigid_curve hr hc) hs n (reduced_finiteHOne hr hc n)

end Center

end
end ANNS.ChapterIV.SmoothCurve
