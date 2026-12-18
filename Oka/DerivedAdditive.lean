module

public import Oka.DerivedScalar

/-! Additivity of the actual right derived functor by adding lifts between injective resolutions. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type*} [Category* D] [Abelian D]

theorem derived_additive (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive where
  map_add := by
    intro M N a b
    let P := injectiveResolution M
    let Q := injectiveResolution N
    let l := InjectiveResolution.desc a Q P
    let r := InjectiveResolution.desc b Q P
    have hl : P.ι.f 0 ≫ l.f 0 = a ≫ Q.ι.f 0 := by simp [l]
    have hr : P.ι.f 0 ≫ r.f 0 = b ≫ Q.ι.f 0 := by simp [r]
    have hs : P.ι.f 0 ≫ (l+r).f 0 = (a+b) ≫ Q.ι.f 0 := by
      rw [HomologicalComplex.add_f_apply,Preadditive.comp_add,hl,hr,Preadditive.add_comp]
    rw [← cancel_mono (Q.isoRightDerivedObj F n).hom,Preadditive.add_comp,
      InjectiveResolution.isoRightDerivedObj_hom_naturality (a+b) P Q (l+r) hs,
      InjectiveResolution.isoRightDerivedObj_hom_naturality a P Q l hl,
      InjectiveResolution.isoRightDerivedObj_hom_naturality b P Q r hr,
      CategoryTheory.Functor.map_add,Preadditive.comp_add]
end Oka.Grauert.Horseshoe
