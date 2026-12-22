module

public import ANNSUedaBridge.RossiCurve
public import ANNSUedaBridge.Good

/-! # ANNS IV.6.15. The intrinsic formal principle for a mathlib complex surface -/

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

open ANNS.ChapterV.Surface

omit [T2Space X] [SecondCountableTopology X] in
theorem model_matches : SurfaceMatch (modelAtlas X) :=
  fun _ _ => good

/-- Strong 1-convexity and the exceptional set are those of III.2.183. -/
def Strong (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] :=
  StronglyOneConvex (example_2_31_i (modelAtlas X).manifold)

def center (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] : Set X :=
  compactLocus (modelAtlas X).object

variable (hr : ReducedAnalyticCurve C) (s : Strong X) (z : C = center X)
include hr s z

theorem separation : Kfor C = ⊥ :=
  strong_separation model_matches hr s z

theorem surface_6_15 : Line.FPLB C :=
  theorem_6_15 model_matches hr s z

theorem analytic_frame {T : Type} {B : T → Set X} (P : Line B) (h : C ⊆ ⋃ i,B i)
    (a : P.FormalFrame C) : P.TrivialNear C :=
  Line.FPLB.trivial P (surface_6_15 hr s z) h a

theorem panel_test (D : Panels C) : ∃ n : ℕ,∀ u : D.cycles,D.toJet n u = 0 ↔ D.toGerm u = 0 :=
  jet_detection model_matches hr s z D

end RossiTest
end
end ANNS.ChapterIV.JetTopology
