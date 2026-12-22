module

public import ANNSUedaBridge.RossiPanel

/-! # ANNS IV.6.15. The formal principle on a strongly 1-convex surface with reduced exceptional curve -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {Ω : Set X} {A : Cover C J Ω} {n : ℕ}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
open scoped Center.Layer Line.GlobalJet

variable [T2Space X] [SecondCountableTopology X]
    (e : SurfaceMatch L) (hr : ReducedAnalyticCurve C)
    (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : C = compactLocus L.object)

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
include s z in
theorem compact_center : IsCompact C := by
  obtain ⟨T,f,p⟩ := (Bump.strong_iff_contraction (example_2_31_i L.manifold) L.manifold).mp s
  exact (congrArg IsCompact (z.trans (p.locus (example_2_31_i L.manifold)))).mpr p.compact

omit [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
include s z in
theorem rossi_basis : RossiBasis (example_2_31_i L.manifold) C :=
  z.symm ▸ Bump.intrinsic_basis (example_2_31_i L.manifold) L.manifold s

include e hr s z

theorem strong_separation : Kfor C = ⊥ :=
  kernel_trivial e hr (compact_center s z) (rossi_basis s z)

/-- IV.6.15 for surfaces, including singular or reducible exceptional curves.
No flatness, smoothness of the center or Hausdorff assumption on H¹ is used. -/
theorem theorem_6_15 : Line.FPLB C :=
  formal_principle e hr (compact_center s z) (rossi_basis s z)

theorem jet_detection (D : Panels C) :
    ∃ n : ℕ,∀ u : D.cycles,D.toJet n u = 0 ↔ D.toGerm u = 0 :=
  finite_on e hr (compact_center s z) (rossi_basis s z) D

end RossiTest
end
end ANNS.ChapterIV.JetTopology
