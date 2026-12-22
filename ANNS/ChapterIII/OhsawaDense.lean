module

public import ANNS.ChapterIII.OhsawaSequences
public import ANNS.ChapterIII.OhsawaDivisor
public import ANNS.ChapterIII.OhsawaLimit

/-! # ANNS III.2.194. Density of the canonical direct limit in the compact-open topology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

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
open ComplexGeometry.AnalyticGeometry
open Cartier Cartier.Twist
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)

def canonicalMap (b : A.Pure n) :
    Limit (divisorSection hD) b n →ₗ[ℂ] ScalarHol A (outside A D) n :=
  fromLimit (divisorFrame hD) (divisorSection hD) b n (fun _ hx =>
    section_read _ (divisor_nonzero hD) hx)

theorem canonical_compute (b : A.Pure n) (j : ℕ) (u : stage (divisorLine A D) n j) :
    canonicalMap hD b (includeStage (divisorSection hD) b n j u) =
      divide (divisorFrame hD) j u :=
  fromLimit_compute _ _ _ _ _ _ _

variable [CompactSpace X] (h : (divisorLine A D).data.Metric) {g : Fundamental.Metric b}

theorem divisor_sequence (Kah : g.Kahler)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef)
    (v : ScalarHol A (outside A D) n) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ w : ∀ j, stage (divisorLine A D) n (d j),
      Converges g (fun j => divide (divisorFrame hD) (d j) (w j)) v := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  exact approx_sequence g (B:=stage (divisorLine A D) n)
    (fun j u => divide (divisorFrame hD) j u) v fun _ k i _ he =>
      divisor_approximation hD h Kah a v k i he

theorem dense_limit (Kah : g.Kahler)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let _ := compactOpen A (outside A D) n
    DenseRange (canonicalMap hD b) := by
  intro T v
  obtain ⟨d,_,w,t⟩ := divisor_sequence hD h Kah a v
  exact mem_closure_of_tendsto (s:=Set.range (canonicalMap hD b)) (intrinsic_tendsto g t) (Eventually.of_forall fun j =>
    ⟨_,canonical_compute hD b (d j) (w j)⟩)

end ANNS.ChapterIII.Ohsawa

