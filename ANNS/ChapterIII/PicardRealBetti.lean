module

public import ANNS.ChapterIII.PicardRealParts
public import ANNS.ChapterIII.SingularHodgeComparison
public import ANNS.ChapterIII.OddBetti
public import ANNS.ChapterIII.UedaFiniteDimension

/-! # ANNS III.2.138. The real dimension of H¹(X,ℝ) from the scalar Betti comparison -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} {A : Atlas Y}

attribute [local instance] asReal tower

@[instance_reducible] def realBase (Y : Type) [TopologicalSpace Y] :
    Module ℝ (Class (TopCat.of Y) ℝ) := Cech.realModule (TopCat.of Y)

attribute [local instance] realBase
variable [CompactSpace Y] {b : A.Pure n}

def deRham (g : Fundamental.Metric b) :
    coeffH (TopCat.of Y) ≃ₗ[ℂ] DeRham.Group (IsUnitaryFlat.trivial A 1) 1 :=
  ((LocalDeRham.H (TopCat.of Y) 1).mapIso (DeRham.frameConstants g)).toLinearEquiv.trans
    (DeRham.sheafComparison (IsUnitaryFlat.trivial A 1) b 1)

include b in
theorem real_betti (g : Fundamental.Metric b) :
    Module.finrank ℝ (Class (TopCat.of Y) ℝ) = DeRham.betti A 1 := by
  let _ := finite_dimension (X:=TopCat.of Y) A
  have he := (realParts (TopCat.of Y)).finrank_eq
  rw [Module.finrank_prod,← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,
    (deRham g).finrank_eq] at he
  unfold DeRham.betti
  omega

theorem real_dimension (g : Fundamental.Metric b) (hg : g.Kahler) :
    Module.finrank ℝ (Class (TopCat.of Y) ℝ) = 2 * DeRham.number A 0 1 :=
  (real_betti g).trans (DeRham.first_betti g hg)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
