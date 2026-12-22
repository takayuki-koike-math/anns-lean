module

public import ANNS.ChapterIII.OhsawaComparison

/-! # ANNS III.2.194. Runge approximation for canonical sections on the complement of an effective divisor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000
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
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.Tangent ComplexGeometry.AnalyticGeometry
open Descent.Frame (sec)
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)

def rungeMap (b : A.Pure n) :
    SectionLimit (divisorSection hD) b →+ target b (outside A D) :=
  (asScalar b (outside A D)).symm.toAddMonoidHom.comp
    ((canonicalMap hD b).toAddMonoidHom.comp (compareLimit (divisorSection hD) b))

theorem runge_form (b : A.Pure n) (v : SectionLimit (divisorSection hD) b) :
    asScalar b _ (rungeMap hD b v) =
      canonicalMap hD b (compareLimit (divisorSection hD) b v) :=
  AddEquiv.apply_symm_apply _ _

theorem runge_compute (b : A.Pure n) (i : ℕ) (s : source b (divisorLine A D) i) :
    asScalar b _ (rungeMap hD b (includeSection (divisorSection hD) b i s)) =
      divide (divisorFrame hD) i (asForm b (divisorLine A D) i s) := by
  rw [runge_form,compare_compute,canonical_compute]

theorem runge_inverse (b : A.Pure n) (i : ℕ) (s : source b (divisorLine A D) i) :
    liftPower (divisorFrame hD) i
      (asScalar b _ (rungeMap hD b (includeSection (divisorSection hD) b i s))) =
    restrictHol (outside A D) (asForm b (divisorLine A D) i s) := by
  rw [runge_compute,divide_inverse]

variable [CompactSpace X] (h : (divisorLine A D).data.Metric)

theorem theorem_2_194 {g : Fundamental.Metric b} (Kah : g.Kahler)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let _ := uniformTopology b (outside A D)
    DenseRange (rungeMap hD b) := by
  intro T v
  let _ := compactOpen A (outside A D) n
  obtain ⟨d,_,w,t⟩ := divisor_sequence hD h Kah a (asScalar b _ v)
  let f (j : ℕ) := includeSection (divisorSection hD) b (d j)
    ((asForm b (divisorLine A D) (d j)).symm (w j))
  have q : Tendsto (fun j => rungeMap hD b (f j)) atTop (𝓝 v) := by
    apply (asScalar_inducing b (outside A D)).tendsto_nhds_iff.mpr
    apply (intrinsic_tendsto g t).congr'
    filter_upwards with j
    simp only [f,Function.comp_apply,runge_compute,AddEquiv.apply_symm_apply]
  exact mem_closure_of_tendsto (s:=Set.range (rungeMap hD b)) q
    (Eventually.of_forall fun j => ⟨f j,rfl⟩)

end ANNS.ChapterIII.Ohsawa
