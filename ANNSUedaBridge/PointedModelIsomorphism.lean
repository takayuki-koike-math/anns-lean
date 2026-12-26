module

public import ANNSUedaBridge.PointedModelComposition

/-! # ANNS IV.1.13. Pointed biholomorphisms after shrinking -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace RedCpxSp

open ANM
variable {A B C : RedCpxSp} {x : A.X.space} {y : B.X.space} {z : C.X.space}

/-- The pointed, ideal-free form of Lemma IV.1.7. -/
theorem example_1_13_isIso (f : A.atPoint x ⟶ B.atPoint y) :
    IsIso f ↔ ∃ (U : Opens A.X.space) (V : Opens B.X.space) (a : x ∈ U) (b : y ∈ V)
      (e : A.X.restrict U ≅ B.X.restrict V) (d : e.hom.val.base ⟨x,a⟩ = ⟨y,b⟩),
      (pointedRep a (e.hom ≫ B.X.inclusion V) (congrArg Subtype.val d)).arrow = f := by
  constructor
  · intro hf
    obtain ⟨U,V,c,k,e,h,t⟩ := (lemma_1_7 f).mp hf
    have a : x ∈ U := point_covers.mp c
    have b : y ∈ V := point_covers.mp k
    exact ⟨U,V,a,b,e,(matches_iff_point a b e).mp h,t⟩
  rintro ⟨U,V,a,b,e,d,rfl⟩
  exact ((matches_iff_point a b e).mpr d).isIso (point_covers.mpr a) (point_covers.mpr b)

theorem example_1_13_iso (x : A.X.space) (y : B.X.space) :
    (A.atPoint x).space = (B.atPoint y).space ↔
      ∃ (U : Opens A.X.space) (V : Opens B.X.space) (a : x ∈ U) (b : y ∈ V)
        (e : A.X.restrict U ≅ B.X.restrict V), e.hom.val.base ⟨x,a⟩ = ⟨y,b⟩ := by
  rw [space_eq_iff_biholomorphic]
  constructor
  · rintro ⟨U,V,c,d,e,h⟩
    exact ⟨U,V,point_covers.mp c,point_covers.mp d,e,(matches_iff_point _ _ e).mp h⟩
  · rintro ⟨U,V,a,b,e,d⟩
    exact ⟨U,V,point_covers.mpr a,point_covers.mpr b,e,(matches_iff_point a b e).mpr d⟩

end RedCpxSp
end
end ANNS.ChapterIV