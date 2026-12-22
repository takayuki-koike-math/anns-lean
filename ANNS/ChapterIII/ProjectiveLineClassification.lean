module

public import ANNS.ChapterIII.ProjectivePicard

/-! # ANNS III.2.141. Classification by the negative powers of the tautological bundle -/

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


abbrev twisting (m : ℤ) : BundleOnLine := Tautological.twist (ProjectiveMetric.basis 1) m

theorem degree_twist (m : ℤ) : projectiveDegree (Line.cl (twisting m)) = m := by
  rw [twisting,Tautological.twist_class,map_zsmul]
  change -m • projectiveDegree (Line.cl taut) = _
  rw [projective_negative,zsmul_eq_mul,Int.cast_id,mul_neg_one,neg_neg]

theorem degree_iff (L : BundleOnLine) (m : ℤ) :
    projectiveDegree (Line.cl L) = m ↔ HolBundle.Isomorphic L (twisting m) := by
  rw [← Line.eq_iff,← projectiveDegree.injective.eq_iff,degree_twist]

theorem degree_iso (L M : BundleOnLine) :
    LineDegree.period (integralC1 L) = LineDegree.period (integralC1 M) ↔
      HolBundle.Isomorphic L M := by
  rw [projective_period,projective_period,Int.cast_inj,projectiveDegree.injective.eq_iff,
    Line.eq_iff]

theorem projective_sheaf (L : BundleOnLine) (m : ℤ) :
    projectiveDegree (Line.cl L) = m ↔ Nonempty (L.sheaf ≅ Tautological.O (ProjectiveMetric.basis 1) m) :=
  (degree_iff L m).trans (HolBundle.isomorphic_iff _ _)

theorem unique_twist (L : BundleOnLine) :
    ∃! m : ℤ, HolBundle.Isomorphic L (Line.zpower taut (-m)) :=
  ⟨_,(degree_iff L _).mp rfl,fun m hm => ((degree_iff L m).mpr hm).symm⟩

theorem proposition_2_141_projective :
    Bijective (fun L : PicOne => LineDegree.degree (Picard.c1 manifold L)) ∧
    ∀ L : BundleOnLine,∀ m : ℤ,LineDegree.degree (integralC1 L) = m ↔
      HolBundle.Isomorphic L (Line.zpower taut (-m)) := by
  refine ⟨projectiveDegree.bijective,fun L m => ?_⟩
  rw [← projective_class]
  exact degree_iff L m

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve