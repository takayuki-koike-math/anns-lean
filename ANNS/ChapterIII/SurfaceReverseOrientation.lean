module

public import ANNS.ChapterIII.SurfaceIntegerDegree

/-! # ANNS III.2, (197). Changing the orientation and fixing its sign -/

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

omit [T2Space X] [CompactSpace X] in
def reverse : Orientation T.openStar where
  dim := o.dim
  nonempty := o.nonempty
  sign t := -o.sign t
  unit t := by
    rcases o.unit t with h|h <;> rw [h] <;> decide
  paired e := by
    rcases o.paired e with v|⟨a,b,hne,w⟩
    · exact Or.inl v
    exact Or.inr ⟨b,a,hne.symm,fun t => by rw [neg_mul,w,neg_sub]⟩
  connected a b := by
    induction o.connected a b with
    | rel a b h =>
      obtain ⟨e,he⟩ := h
      exact .symm b a (.rel b a ⟨e,fun t => by rw [neg_mul,he,neg_sub]⟩)
    | refl a => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ f g => exact .trans _ _ _ f g

omit [T2Space X] in
theorem reverse_eval (v : H₂ T.openStar) :
    (reverse T o).degreeEquiv v = -o.degreeEquiv v := by
  obtain ⟨w,rfl⟩ := onto T.openStar v
  rw [Orientation.degree_eval,Orientation.degree_eval,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => neg_mul _ _

omit [T2Space X] in
theorem reverse_degree (M : Classes A.object) :
    degree T (reverse T o) h M = -degree T o h M :=
  reverse_eval T o _

variable (b : A.Pure 1)

include b in
theorem choose_sign (f : Classes A.object →+ ℤ) {P : Classes A.object} (hp : f P = 1) :
    ∃ s : Orientation T.openStar,(s = o ∨ s = reverse T o) ∧ ∀ L, degree T s h L = f L := by
  rcases oriented_sign T o h f b hp with a|a
  · exact ⟨o,Or.inl rfl,fun L => (a L).symm⟩
  exact ⟨reverse T o,Or.inr rfl,fun L => (reverse_degree T o h L).trans (a L).symm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve