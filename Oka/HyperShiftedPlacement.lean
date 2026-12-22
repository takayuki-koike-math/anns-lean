module

public import Oka.HyperPlacedDerived
public import Oka.HyperRawEdge
public import Oka.HyperEdgeTransport

/-! Shift single terms inside bounded below complexes. Shifted isomorphisms induce isomorphisms between the corresponding cohomology groups. -/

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
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
variable {K L : CochainComplex.Plus C} {r : ℤ} (a : K ⟶ L⟦r⟧)

def placeShift (X : C) (i : ℤ) : (place C 0).obj X ≅ ((place C i).obj X)⟦i⟧ :=
  (CochainComplex.Plus.ι C).preimageIso
    (((CochainComplex.singleFunctors C).shiftIso i 0 i (add_zero i)).symm.app X ≪≫
      ((CochainComplex.Plus.ι C).commShiftIso i).symm.app ((place C i).obj X))

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
theorem map_shift_f (n : ℤ) :
    (ShiftedHom.map (ShiftedHom.map a F.mapCochainComplexPlus)
      (CochainComplex.Plus.ι D)).f n =
      F.map ((ShiftedHom.map a (CochainComplex.Plus.ι C)).f n) := by
  rw [map_complex_ι]
  exact comp_id _

theorem derivedLink_iso (n m : ℤ) (e : r+n=m) [IsIso a] :
    IsIso (derivedLink F (ShiftedHom.map a Plus.Q) n m e) := by
  have a₁ : IsIso (ShiftedHom.map a Plus.Q) := by unfold ShiftedHom.map; infer_instance
  have a₂ : IsIso (ShiftedHom.map (ShiftedHom.map a Plus.Q) F.rightDerivedFunctorPlus) := by
    unfold ShiftedHom.map
    infer_instance
  let t := (Plus.homologyFunctor D 0).shift n
  let i := t.mapIso (asIso (ShiftedHom.map (ShiftedHom.map a Plus.Q) F.rightDerivedFunctorPlus))
  let j := ((Plus.homologyFunctor D 0).shiftIso r n m e).app
    (F.rightDerivedFunctorPlus.obj (Plus.Q.obj L))
  exact inferInstanceAs (IsIso (i ≪≫ j).hom)

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
theorem shifted_iso [IsIso a] : IsIso (ShiftedHom.map a F.mapCochainComplexPlus) := by
  unfold ShiftedHom.map
  infer_instance
end Oka.Grauert.Hyper.Exchange
