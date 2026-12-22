module

public import ANNS.ChapterIII.CurveChernSurjection
public import ANNS.ChapterIII.ProjectiveHodgeNumbers
public import ANNS.ChapterIII.DegreeSummary
public import ANNS.ChapterIII.PicardFrameClass

/-! # ANNS III.2.141. The Picard group of the projective line and its integral degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

open ProjectiveAtlas LineDegree DeRham

abbrev POne := standard 1
theorem manifold : IsComplexSpace POne.object := by
  let := ProjectiveAtlas.countable (E:=H (1+1))
  exact example_2_31_i POne.manifold
abbrev PicOne := Classes POne.object


theorem projective_O : Subsingleton (Hs (Picard.O POne.object) 1) := by
  let _ := Torus.finite_O (fs 1)
  have he : Module.finrank ℂ (Hs (Picard.O POne.object) 1) = 0 := by
    refine (Torus.complex_dimension (b:=ProjectiveMetric.pureStd 1)).trans ?_
    rw [example_2_128]
    decide
  exact Module.finrank_zero_iff.mp he

theorem projective_bijective : Bijective (Picard.c1 manifold) :=
  ⟨c1_injective_of_vanishing manifold projective_O,c1_surjective (ProjectiveMetric.pureStd 1) manifold⟩

def projectiveChern : PicOne ≃+ H2 :=
  AddEquiv.ofBijective (Picard.c1 manifold) projective_bijective

def projectiveDegree : PicOne ≃+ ℤ := projectiveChern.trans LineDegree.degree

theorem projective_class (L : BundleOnLine) :
    projectiveDegree (Line.cl L) = LineDegree.degree (integralC1 L) :=
  congrArg LineDegree.degree (Picard.Manifold.c1_eq L manifold)

theorem projective_positive : projectiveDegree (Line.cl hyperplane) = 1 :=
  (projective_class _).trans degree_dual

theorem projective_negative : projectiveDegree (Line.cl taut) = -1 :=
  (projective_class _).trans degree_taut

theorem projective_period (L : BundleOnLine) :
    LineDegree.period (integralC1 L) = (projectiveDegree (Line.cl L) : ℝ) := by
  rw [period_degree,projective_class]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve