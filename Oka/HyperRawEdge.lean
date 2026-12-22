module

public import Oka.HyperShiftComplexEdge
public import Oka.HyperShiftedCohomology

/-! The comparison on cochain cohomology respects arbitrary shifted morphisms in the bounded-below subcategory. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 149000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {K L : CochainComplex.Plus C} {r : ℤ} (n m : ℤ) (e : r+n=m)

theorem complex_edge {A B : CochainComplex C ℤ} (v : A ⟶ B⟦r⟧) :
    (HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
        (ShiftedHom.map v (F.mapHomologicalComplex (.up ℤ))) n m e ≫ hom F (B.sc m) =
    hom F (A.sc n) ≫ F.map ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap v n m e) := by
  let M := F.mapHomologicalComplex (.up ℤ)
  change ((HomologicalComplex.homologyFunctor D (.up ℤ) n).map
    (M.map v ≫ (M.commShiftIso r).hom.app B) ≫
    ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso r n m e).hom.app (M.obj B)) ≫
    hom F (B.sc m) = hom F (A.sc n) ≫ F.map (HomologicalComplex.homologyMap v n ≫
      ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso r n m e).hom.app B)
  erw [CategoryTheory.Functor.map_comp,assoc,assoc,← shift_hom F B r n m e,
    ← assoc,hom_natural F ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map v),
    assoc,← F.map_comp]
  rfl

omit [PreservesFiniteLimits F] in
theorem map_complex_ι (u : K ⟶ L⟦r⟧) :
    ShiftedHom.map (ShiftedHom.map u F.mapCochainComplexPlus) (CochainComplex.Plus.ι D) =
      ShiftedHom.map (ShiftedHom.map u (CochainComplex.Plus.ι C)) (F.mapHomologicalComplex (.up ℤ)) := by
  have h := square₂ u F.mapCochainComplexPlus (CochainComplex.Plus.ι D) (CochainComplex.Plus.ι C)
    (F.mapHomologicalComplex (.up ℤ)) F.mapCochainComplexPlusCompι.hom
  simp only [CategoryTheory.Functor.mapCochainComplexPlusCompι_hom_app] at h
  erw [id_comp,CategoryTheory.Functor.map_id,comp_id] at h
  exact h.symm

@[reassoc]
theorem raw_edge (u : K ⟶ L⟦r⟧) :
    rawLink (ShiftedHom.map u F.mapCochainComplexPlus) n m e ≫ hom F (L.obj.sc m) =
      hom F (K.obj.sc n) ≫ F.map (rawLink u n m e) := by
  unfold rawLink
  rw [map_complex_ι]
  exact complex_edge F n m e _
end Oka.Grauert.Hyper.Exchange
