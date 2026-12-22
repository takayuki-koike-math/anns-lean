module

public import ANNS.ChapterIII.CurveIndexFormula
public import ANNS.ChapterIII.SurfaceReverseOrientation

/-! # ANNS III.2, (197). Orientation selected by positivity on the divisor of one point -/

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

attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X] (b : A.Pure 1)
open Principal

/-- Of the two orientations, select the one for which a simple zero
has positive index. The point does not have to be prescribed. -/
def PositiveSign : Prop :=
  ∃ P : Weil.Component A.object, 0 < degree T o h (lineOf A.manifold (single P))

include b o in
theorem positive_sign :
    ∃ s : Orientation T.openStar,(s = o ∨ s = reverse T o) ∧ PositiveSign T s h := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  let P := point A.manifold (A.pure_iff.mpr b) z
  obtain ⟨s,hs,e⟩ := choose_sign T o h b _ (value_one b P)
  exact ⟨s,hs,P,by rw [e,value_one]; decide⟩

theorem sign_iff :
    PositiveSign T o h ↔ ∀ L, degree T o h L = algebraicDegree b L := by
  constructor
  · rintro ⟨P,hp⟩
    rcases oriented_sign T o h _ b (value_one b P) with e|e
    · exact fun L => (e L).symm
    have hn := e (lineOf A.manifold (single P))
    rw [value_one] at hn
    omega
  intro e
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  exact ⟨point A.manifold (A.pure_iff.mpr b) z,by rw [e,value_one];decide⟩

include b in
theorem reverse_iff :
    PositiveSign T (reverse T o) h ↔ ¬PositiveSign T o h := by
  constructor
  · intro he hn
    obtain ⟨P,hp⟩ := he
    rw [reverse_degree,(sign_iff T o h b).mp hn,value_one] at hp
    omega
  intro hn
  obtain ⟨s,(rfl|rfl),hs⟩ := positive_sign T o h b
  · exact (hn hs).elim
  exact hs

include b in
theorem formula_197 (ho : PositiveSign T o h) (D : Weil.Divisor A.object) :
    degree T o h (lineOf A.manifold D) = ∑ P ∈ points D,D.val P := by
  rw [(sign_iff T o h b).mp ho,divisor_value]

include b in
theorem absolute_count (D : Weil.Divisor A.object) :
    |degree T o h (lineOf A.manifold D)| = |∑ P ∈ points D,D.val P| := by
  obtain ⟨s,hs,hp⟩ := positive_sign T o h b
  have he := formula_197 T s h b hp D
  rcases hs with rfl|rfl
  · rw [he]
  rw [reverse_degree] at he
  rw [← he,abs_neg]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve