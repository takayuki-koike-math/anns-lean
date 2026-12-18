module

public import Oka.AnalyticSpaceSteinImage
public import Oka.AnalyticSpacePatchProduct
public import Oka.AnalyticSpaceCoordinatesMorphism
public import Oka.NormalizeFactorProper

/-! The proper image of a finite tuple over a proper morphism realizes the tuple on a quotient with sectionwise faithful pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinModel
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}
variable {I : Type} [Fintype I]

theorem coordinate_test (s : I → Coeff X.R ⊤) (x y : X) :
    (Coordinates.morphism s).base x = (Coordinates.morphism s).base y ↔
      ∀ i, X.evaluations.ev ⟨x,trivial⟩ (s i) = X.evaluations.ev ⟨y,trivial⟩ (s i) :=
  ⟨fun h i => congrArg (fun p : SteinFactor.affine I => p.val i) h,
    fun h => Subtype.ext (funext h)⟩

theorem graph (f : X ⟶ Y) (h : IsProperMap f.base) (s : I → Coeff X.R ⊤) :
    ∃ (K : AnalyticSpace) (q : X ⟶ K) (l : K ⟶ Y),
      q ≫ l = f ∧ Topology.IsQuotientMap q.base ∧
      (∀ U, Function.Injective (pull q.lift.σ U)) ∧
      (∀ i, ∃ t, pull q.lift.σ ⊤ t = s i) ∧
      ∀ x y, q.base x = q.base y ↔ f.base x = f.base y ∧
        ∀ i, X.evaluations.ev ⟨x,trivial⟩ (s i) = X.evaluations.ev ⟨y,trivial⟩ (s i) := by
  let Z := Coordinates.space I
  let m := Coordinates.morphism s
  let b := ProductPatch.pair f m
  have d : b ≫ ProductPatch.left Y Z = f := ProductPatch.pair_left f m
  have hb : IsProperMap b.base :=
    Normalize.proper_left (k := (ProductPatch.left Y Z).base)
      (congrArg (fun r : X ⟶ Y => r.base) d) h
  let q := ProperImage.core b hb
  let j := ProperImage.inclusion b hb
  have e : q ≫ j = b := ProperImage.factorization b hb
  refine ⟨_,q,j ≫ ProductPatch.left Y Z,?_,(ProperImage.proper b hb).isClosedMap.isQuotientMap
    q.base.hom.continuous (ProperImage.onto b hb),injective b hb,?_,?_⟩
  · rw [← Category.assoc,e,d]
  · intro i
    let r := j ≫ ProductPatch.right Y Z
    have a : q ≫ r = m := by
      dsimp only [r]
      rw [← Category.assoc,e,ProductPatch.pair_right]
    exact ⟨Coordinates.tuple r i,(Coordinates.tuple_comp r q i).symm.trans
      (by rw [a,Coordinates.tuple_morphism])⟩
  intro x y
  rw [fibre b hb,ProductPatch.pair_base,ProductPatch.pair_base,Prod.mk.injEq]
  exact and_congr_right' (coordinate_test s x y)
end SteinModel
end Oka.Grauert.AnalyticSpace
