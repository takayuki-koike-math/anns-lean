module

public import Oka.HyperWindowPrefix

/-! An additive functor transports each term of a brutal truncation to the corresponding truncated term, even without exactness. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable (K : CochainComplex C ℤ)
variable {a b c d : EInt} {i j : ℤ}

abbrev mapped := (F.mapHomologicalComplex (.up ℤ)).obj K

def componentMap (a b : EInt) (i : ℤ) :
    F.obj (term K a b i) ≅ term (mapped F K) a b i where
  hom := F.map (into K a b i) ≫ onto (mapped F K) a b i
  inv := into (mapped F K) a b i ≫ F.map (onto K a b i)
  hom_inv_id := by
    by_cases h : active a b i
    · rw [assoc,onto_into_assoc _ h,← F.map_comp,into_onto,F.map_id]
    · exact (F.map_isZero (off_zero K h)).eq_of_src _ _
  inv_hom_id := by
    by_cases h : active a b i
    · erw [assoc,← F.map_comp_assoc,onto_into _ h,F.map_id,id_comp,into_onto]
    · exact (off_zero (mapped F K) h).eq_of_src _ _

theorem component_diff (a b : EInt) (i j : ℤ) :
    (componentMap F K a b i).hom ≫ diff (mapped F K) a b i j =
      F.map (diff K a b i j) ≫ (componentMap F K a b j).hom := by
  by_cases h : active a b i
  · by_cases v : active a b j
    · change (F.map _ ≫ _) ≫ _ = _ ≫ F.map _ ≫ _
      erw [diff,diff,assoc,onto_into_assoc _ h,← F.map_comp_assoc,← F.map_comp_assoc,
        assoc,assoc,onto_into _ v,comp_id]
    · exact (off_zero (mapped F K) v).eq_of_tgt _ _
  · exact (F.map_isZero (off_zero K h)).eq_of_src _ _
end Oka.Grauert.Hyper.Terms
