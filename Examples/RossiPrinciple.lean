import ANNSUedaBridge.RossiConsequences
open Set Function TopologicalSpace
open scoped Classical Manifold ContDiff
open ANNS.ChapterIV ANNS.ChapterIV.JetTopology ANNS.ChapterIV.SmoothCurve
open ANNS.ChapterIV.JetTopology.RossiTest
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped Center.Layer Line.GlobalJet
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] [T2Space X] [SecondCountableTopology X]
    {C : Set X} (hr : ReducedAnalyticCurve C) (s : Strong X) (z : C = center X)
include hr s z

example : Line.FPLB C := surface_6_15 hr s z

example {T : Type} {V : T → Set X} (P : Line V) (h : C ⊆ ⋃ i,V i)
    (f : P.FormalFrame C) : P.TrivialNear C :=
  analytic_frame hr s z P h f

example {T : Type} {V : T → Set X} (P : Line V) (h : C ⊆ ⋃ i,V i)
    (f : ∀ n,P.JetTrivial C n) : P.TrivialNear C :=
  (analytic_iff_all_jets hr s z P h).mpr f

example : Injective (AnalyticPicard.rho C) := rho_injective hr s z

example (D : Panels C) :
    ∃ n : ℕ,∀ u : D.cycles,D.toJet n u = 0 ↔ D.toGerm u = 0 :=
  panel_test hr s z D

example (D : Panels C) : FiniteDimensional ℂ (LinearMap.range D.toGerm) :=
  finite_image hr s z D

example {ι : Type} (P : ι → Panels C) :
    @T2Space (convergent C).HOne (Families.topology P) :=
  separated hr s z P
end

#print axioms ANNS.ChapterIV.JetTopology.RossiTest.project_zero
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.equation
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.power_zero
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.additive
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.detect
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.surface
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Sec
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.pt_res
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.onOpen
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.pt_onOpen
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.spread
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.spread_iff
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.spread_le
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.outside
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.outside_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.pt_ext
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.ambient
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.ambient_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.scalars
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.O
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.cut
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.vertex
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.vertex_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.liftZero
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.vertex_lift
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.delta_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.next_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Multiple
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.away
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.scalar_exact
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.exponent
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.part
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.edges
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.edges_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.cocycle
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.trace
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.trace_total
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.within
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.refinement
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.primitive
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.difference
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.zero_of_exact
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Patches.zero_of_residual
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.Ind
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.patch
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.expand
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.tentative
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.tentative_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.trial
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.errorTerm
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.zone
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.err_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.equationOn
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.equationOn_pt
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.divides
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.window_multiple
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.all_pairs
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.PatchExtension.exact_of_solution
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.formula_308
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.strong_308
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.finite_on
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.separates
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.kernel_trivial
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.formal_principle
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.compact_center
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.rossi_basis
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.strong_separation
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.theorem_6_15
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.jet_detection
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.model_matches
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.Strong
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.center
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.separation
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.surface_6_15
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.analytic_frame
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.panel_test
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.finite_image
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.separated
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.analytic_iff_all_jets
#print axioms ANNS.ChapterIV.JetTopology.RossiTest.rho_injective
