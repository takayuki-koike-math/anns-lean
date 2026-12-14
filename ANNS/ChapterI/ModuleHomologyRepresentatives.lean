module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # Concrete representatives through the standard module homology isomorphism

The comparison uses mathlib's actual homology objects, cycles maps and
kernel/image quotient. It applies to arbitrary complex shapes and handles
endpoints through explicit predecessor and successor indices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory

namespace ANNS.ModuleHomologyRepresentatives

universe u v
variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    (i j k : ι) (hi : c.prev j=i) (hk : c.next j=k)
    (S : ShortComplex (ModuleCat.{v} R)) (eS : K.sc' i j k ≅ S)

def quotientIso : K.homology j ≅ S.moduleCatLeftHomologyData.H :=
  K.homologyIsoSc' i j k hi hk ≪≫ ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso

def cycleMap : K.cycles j ⟶ S.moduleCatLeftHomologyData.K :=
  (K.cyclesIsoSc' i j k hi hk).hom ≫ ShortComplex.cyclesMap eS.hom ≫ S.moduleCatCyclesIso.hom

theorem cycleMap_value : cycleMap K i j k hi hk S eS ≫ S.moduleCatLeftHomologyData.i=
    K.iCycles j ≫ eS.hom.τ₂ := by
  simp [cycleMap,Category.assoc]

theorem quotientIso_projection : K.homologyπ j ≫ (quotientIso K i j k hi hk S eS).hom=
    cycleMap K i j k hi hk S eS ≫ S.moduleCatLeftHomologyData.π := by
  simp [quotientIso,cycleMap,Category.assoc]

theorem quotientIso_apply (z : K.cycles j) (a : S.g.hom.ker)
    (ha : eS.hom.τ₂.hom ((K.iCycles j).hom z)=a.val) :
    (quotientIso K i j k hi hk S eS).hom.hom ((K.homologyπ j).hom z)=Submodule.Quotient.mk a := by
  have hz : (cycleMap K i j k hi hk S eS).hom z=a := by
    apply Subtype.ext
    have he := congrArg (fun f : K.cycles j ⟶ S.X₂ ↦ f.hom z)
      (cycleMap_value K i j k hi hk S eS)
    change ((cycleMap K i j k hi hk S eS).hom z).val=
      eS.hom.τ₂.hom ((K.iCycles j).hom z) at he
    exact he.trans ha
  have he := congrArg (fun f : K.cycles j ⟶ S.moduleCatLeftHomologyData.H ↦ f.hom z)
    (quotientIso_projection K i j k hi hk S eS)
  change (quotientIso K i j k hi hk S eS).hom.hom ((K.homologyπ j).hom z)=
    Submodule.Quotient.mk ((cycleMap K i j k hi hk S eS).hom z) at he
  exact he.trans (congrArg Submodule.Quotient.mk hz)

theorem quotientIso_cyclesMk (x : K.X j)
    (hx : (forget₂ (ModuleCat R) Ab).map (K.d j k) x=0)
    (a : S.g.hom.ker) (ha : eS.hom.τ₂.hom x=a.val) :
    (quotientIso K i j k hi hk S eS).hom.hom
      ((K.homologyπ j).hom (K.cyclesMk x k hk hx))=Submodule.Quotient.mk a := by
  apply quotientIso_apply K i j k hi hk S eS
  have he : (K.iCycles j).hom (K.cyclesMk x k hk hx)=x := K.i_cyclesMk x k hk hx
  rw [he]
  exact ha

theorem cyclesMap_cyclesMk (L : HomologicalComplex (ModuleCat.{v} R) c) (φ : K ⟶ L)
    (x : K.X j) (hx : (forget₂ (ModuleCat R) Ab).map (K.d j k) x=0)
    (y : L.X j) (hy : (forget₂ (ModuleCat R) Ab).map (L.d j k) y=0)
    (hxy : (φ.f j).hom x=y) :
    (HomologicalComplex.cyclesMap φ j).hom (K.cyclesMk x k hk hx)=L.cyclesMk y k hk hy := by
  apply (ModuleCat.mono_iff_injective (L.iCycles j)).mp inferInstance
  have he := congrArg (fun f : K.cycles j ⟶ L.X j ↦ f.hom (K.cyclesMk x k hk hx))
    (HomologicalComplex.cyclesMap_i φ j)
  change (L.iCycles j).hom ((HomologicalComplex.cyclesMap φ j).hom (K.cyclesMk x k hk hx))=
    (φ.f j).hom ((K.iCycles j).hom (K.cyclesMk x k hk hx)) at he
  change (L.iCycles j).hom ((HomologicalComplex.cyclesMap φ j).hom (K.cyclesMk x k hk hx))=
    (L.iCycles j).hom (L.cyclesMk y k hk hy)
  calc
    _ = (φ.f j).hom ((K.iCycles j).hom (K.cyclesMk x k hk hx)) := he
    _ = y := by rw [show (K.iCycles j).hom (K.cyclesMk x k hk hx)=x from K.i_cyclesMk x k hk hx]; exact hxy
    _ = _ := (L.i_cyclesMk y k hk hy).symm

theorem homologyMap_cyclesMk (L : HomologicalComplex (ModuleCat.{v} R) c) (φ : K ⟶ L)
    (x : K.X j) (hx : (forget₂ (ModuleCat R) Ab).map (K.d j k) x=0)
    (y : L.X j) (hy : (forget₂ (ModuleCat R) Ab).map (L.d j k) y=0)
    (hxy : (φ.f j).hom x=y) :
    (HomologicalComplex.homologyMap φ j).hom ((K.homologyπ j).hom (K.cyclesMk x k hk hx))=
      (L.homologyπ j).hom (L.cyclesMk y k hk hy) := by
  have he := congrArg (fun f : K.cycles j ⟶ L.homology j ↦ f.hom (K.cyclesMk x k hk hx))
    (HomologicalComplex.homologyπ_naturality φ j)
  change (HomologicalComplex.homologyMap φ j).hom ((K.homologyπ j).hom (K.cyclesMk x k hk hx))=
    (L.homologyπ j).hom ((HomologicalComplex.cyclesMap φ j).hom (K.cyclesMk x k hk hx)) at he
  rw [cyclesMap_cyclesMk K j k hk L φ x hx y hy hxy] at he
  exact he

end ANNS.ModuleHomologyRepresentatives
