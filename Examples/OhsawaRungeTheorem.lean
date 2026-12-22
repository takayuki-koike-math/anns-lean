import ANNS.ChapterIII.OhsawaRungeTheorem

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Ohsawa
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.Tangent ComplexGeometry.AnalyticGeometry
open Descent.Frame (sec)
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)

example (b : A.Pure n) (i : ℕ) (s : source b (divisorLine A D) i) :
    liftPower (divisorFrame hD) i
      (asScalar b _ (rungeMap hD b (includeSection (divisorSection hD) b i s))) =
    restrictHol (outside A D) (asForm b (divisorLine A D) i s) :=
  runge_inverse hD b i s

example (b : A.Pure n) :
    Bijective (compareLimit (divisorSection hD) b) :=
  ⟨compare_injective _ _,compare_surjective _ _⟩

variable [CompactSpace X] (h : (divisorLine A D).data.Metric)
example {b₂ : A.Pure 2} {g : Fundamental.Metric b₂} (Kah : g.Kahler)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b₂ x).PosDef) :
    let _ := uniformTopology b₂ (outside A D)
    DenseRange (rungeMap hD b₂) :=
  theorem_2_194 hD h Kah a


end ANNS.ChapterIII.Ohsawa
