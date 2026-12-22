module

public import ANNS.ChapterIII.SurfaceDegreeClassification
public import ANNS.ChapterIII.PicardIntegerInvariant

/-! # ANNS III.2, (197). Integral invariants factor through the period of the first Chern class -/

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

open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree
open ANNS.AlgebraicTopology (SingularCohomology)
variable {ι : Type} (T : Triangulation X ι) [LinearOrder T.Vertex]
    (o : Orientation T.openStar)
attribute [local instance] Triangulation.finite_vertices

open CurveIndex
variable [CompactSpace X] (h : IsComplexSpace A.object)

variable (f : Classes A.object →+ ℤ)

omit [T2Space X] in
theorem factor {K : Classes A.object} (hk : degree T o h K = 1) (L : Classes A.object) :
    f L = degree T o h L * f K := by
  have he : Picard.forget h L = Picard.forget h (degree T o h L • K) := by
    rw [← topological_iff T o h,map_zsmul,hk,zsmul_eq_mul,Int.cast_id,mul_one]
  rw [topological_invariant h f he,map_zsmul,zsmul_eq_mul,Int.cast_id]

variable (b : A.Pure 1)

include b in
theorem factors : ∃! a : ℤ, ∀ L, f L = degree T o h L * a := by
  obtain ⟨K,hK⟩ := proposition_2_141 T o h b 1
  refine ⟨_,factor T o h f hK,fun a ha => ?_⟩
  rw [ha K,hK,one_mul]

include b in
theorem oriented_sign {P : Classes A.object} (hp : f P = 1) :
    (∀ L, f L = degree T o h L) ∨ (∀ L, f L = -degree T o h L) := by
  obtain ⟨a,ha,_⟩ := factors T o h f b
  have hu : IsUnit a := isUnit_of_dvd_one ⟨degree T o h P,by rw [mul_comm,← ha,hp]⟩
  have hs : a = 1 ∨ a = -1 := by
    have hav := Int.isUnit_iff_abs_eq.mp hu
    rcases le_total 0 a with ha|ha
    · exact Or.inl ((abs_of_nonneg ha).symm.trans hav)
    rw [abs_of_nonpos ha] at hav
    exact Or.inr (by omega)
  rcases hs with rfl|rfl
  · exact Or.inl fun L => by rw [ha,mul_one]
  · exact Or.inr fun L => by rw [ha,mul_neg_one]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve