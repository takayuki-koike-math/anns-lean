module

public import Oka.HyperLeftHomology

/-! The comparison with a left exact functor respects cohomological shifts of cochain complexes, including the signs of the two boundary maps. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
open HomologicalComplex
variable (K : CochainComplex C ℤ) (r n m : ℤ) (e : r+n=m)

theorem map_index {i j : ℤ} (h : i = j) :
    F.map (K.XIsoOfEq h).hom = (((F.mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq h).hom := by
  subst j
  simp

theorem shift_short :
    F.mapShortComplex.map ((CochainComplex.shiftShortComplexFunctorIso C r n m e).hom.app K) =
      (shortComplexFunctor D (.up ℤ) n).map
        (((F.mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app K) ≫
        (CochainComplex.shiftShortComplexFunctorIso D r n m e).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  ext <;> simp [map_index]

variable [PreservesFiniteLimits F]

theorem shift_hom :
    hom F ((K⟦r⟧).sc n) ≫ F.map (((homologyFunctor C (.up ℤ) 0).shiftIso r n m e).hom.app K) =
    homologyMap (((F.mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app K) n ≫
      ((homologyFunctor D (.up ℤ) 0).shiftIso r n m e).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫ hom F (K.sc m) := by
  have h := hom_natural F ((CochainComplex.shiftShortComplexFunctorIso C r n m e).hom.app K)
  rw [shift_short,ShortComplex.homologyMap_comp,assoc] at h
  simp only [Functor.shiftIso,Functor.ShiftSequence.shiftIso,
    CochainComplex.ShiftSequence.shiftIso_hom_app]
  exact h.symm
end Oka.Grauert.Hyper.Exchange
