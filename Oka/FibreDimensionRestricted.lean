module

public import Oka.FibreDimensionLength

/-! Restricting to a closed subspace adds its defining ideal to the fibre ideal in the formula for the length. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

theorem fibre_comap (P : ClosedIdeal X) (f : X ⟶ Y) (t : P.space) :
    Ideal.comap (P.inclusion.stalkMap t)
      ((closedFibre (P.inclusion ≫ f) ((P.inclusion ≫ f).base t)).ideal t) =
      (closedFibre f (f.base (P.inclusion.base t))).ideal (P.inclusion.base t) ⊔
        P.ideal (P.inclusion.base t) := by
  have e : (P.inclusion ≫ f).stalkMap t =
      (P.inclusion.stalkMap t).comp (f.stalkMap (P.inclusion.base t)) :=
    RingHom.ext (compose_at P.inclusion f t)
  rw [fibre_ideal,fibre_ideal,e,← Ideal.map_map,Ideal.comap_map_of_surjective' _
    (P.immersion.onto t),P.kernel]
  rfl

theorem restricted_length (P : ClosedIdeal X) (f : X ⟶ Y) (t : P.space)
    (h : IsProperMap (P.inclusion ≫ f).base) (i : Function.Injective (P.inclusion ≫ f).base) :
    Colength (X.scalarAt (P.inclusion.base t))
      ((closedFibre f (f.base (P.inclusion.base t))).ideal (P.inclusion.base t) ⊔
        P.ideal (P.inclusion.base t))
      (Forster.number (ProperImage.directStructure (P.inclusion ≫ f)) ((P.inclusion ≫ f).base t)) := by
  rw [← fibre_comap]
  have b := finite_length h (UnitMap.finite_of_injective _ h i) i t
  exact b.comap (P.inclusion.stalkMap t) (P.immersion.onto t) (at_scalar P.inclusion t rfl)

abbrev restriction (P : ClosedIdeal X) (f : X ⟶ Y) (n : ℕ) :=
  (neighbourhood P n).inclusion ≫ f

def lengthAt (P : ClosedIdeal X) (f : X ⟶ Y) (n : ℕ) (y : Y) : ℕ :=
  Forster.number (ProperImage.directStructure (restriction P f n)) y

theorem step_length (a : x ∈ P.locus)
    (h : IsProperMap (restriction P f n).base) (i : Function.Injective (restriction P f n).base) :
    Colength (X.scalarAt x) (step P (closedFibre f (f.base x)) x n)
      (lengthAt P f n (f.base x)) := by
  let t : (neighbourhood P n).space :=
    (⟨x,(neighbourhood_locus P n).ge a⟩ : (neighbourhood P n).locus)
  exact restricted_length _ f t h i
end Oka.Grauert.AnalyticSpace.FibreDimension
