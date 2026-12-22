module

public import ANNS.ChapterIII.OhsawaDense
public import ANNS.ChapterIII.ScalarFormKernel
public import ANNS.ChapterIII.CanonicalSheaf

/-! # ANNS III.2.194. Twisted canonical sections and their realization as holomorphic top forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3880000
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
variable {L : HolBundle.Object A 1} (σ : Global L) (b : A.Pure n)

abbrev twistSheaf (L : HolBundle.Object A 1) (j : ℕ) :=
  (Modules.tensor (HolBundle.Line.power L j).sheaf).obj (Tangent.canonical b).sheaf

abbrev source (L : HolBundle.Object A 1) (j : ℕ) := sec (twistSheaf b L j) ⊤

abbrev target (U : Opens X) := sec (Tangent.canonical b).sheaf U

def canonicalTensorIso (L : HolBundle.Object A 1) (j : ℕ) :
    twistSheaf b L j ≅ omegaWith b n (HolBundle.Line.power L j) :=
  (Modules.tensor (HolBundle.Line.power L j).sheaf).mapIso (canonicalIso b) ≪≫
    omegaTensor b n (HolBundle.Line.power L j)

def asForm (L : HolBundle.Object A 1) (j : ℕ) : source b L j ≃+ stage L n j :=
  (RankDescent.localIso (canonicalTensorIso b L j) ⊤).toAddEquiv.trans
    (omegaSections b n (HolBundle.Line.power L j) ⊤)

def asScalar (U : Opens X) : target b U ≃+ ScalarHol A U n :=
  (RankDescent.localIso (canonicalIso b) U).toAddEquiv.trans (scalarSections b n U)

abbrev uniformTopology (U : Opens X) : TopologicalSpace (target b U) :=
  TopologicalSpace.induced (asScalar b U) (compactOpen A U n)

theorem asScalar_inducing (U : Opens X) :
    let _ := compactOpen A U n
    let _ := uniformTopology b U
    Topology.IsInducing (asScalar b U) := by
  intro _ _
  exact ⟨rfl⟩

end ANNS.ChapterIII.Ohsawa
