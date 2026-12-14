module

public import ANNS.ChapterI.ChainCohomology

/-! # Concrete quotient maps are mathlib's actual homology maps

This adapter retains the map on cycle representatives. The bijectivity
criterion therefore applies to the actual inclusion, rather than merely
constructing unrelated isomorphic vector spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.SubcomplexHomology

universe u v
variable {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ T)

def concreteCycles : S.g.hom.ker →ₗ[R] T.g.hom.ker where
  toFun x := ⟨φ.τ₂.hom x.val,by
    have he := congrArg (fun f : S.X₂ ⟶ T.X₃ ↦ f.hom x.val) φ.comm₂₃
    change T.g.hom (φ.τ₂.hom x.val)=φ.τ₃.hom (S.g.hom x.val) at he
    exact he.trans (by rw [x.property,map_zero])⟩
  map_add' x y := Subtype.ext (φ.τ₂.hom.map_add x.val y.val)
  map_smul' z x := Subtype.ext (φ.τ₂.hom.map_smul z x.val)

theorem concreteCycles_boundary (x : S.X₁) :
    concreteCycles φ (S.moduleCatToCycles x)=T.moduleCatToCycles (φ.τ₁.hom x) := by
  apply Subtype.ext
  exact (congrArg (fun f : S.X₁ ⟶ T.X₂ ↦ f.hom x) φ.comm₁₂).symm

def quotientMap : S.moduleCatLeftHomologyData.H →ₗ[R] T.moduleCatLeftHomologyData.H :=
  S.moduleCatToCycles.range.mapQ T.moduleCatToCycles.range (concreteCycles φ) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨φ.τ₁.hom x,(concreteCycles_boundary φ x).symm⟩)

theorem quotientMap_mk (x : S.g.hom.ker) :
    quotientMap φ (Submodule.Quotient.mk x)=Submodule.Quotient.mk (concreteCycles φ x) := rfl

theorem concreteCycles_naturality :
    ShortComplex.cyclesMap φ ≫ T.moduleCatCyclesIso.hom=
      S.moduleCatCyclesIso.hom ≫ ModuleCat.ofHom (concreteCycles φ) := by
  apply (cancel_mono T.moduleCatLeftHomologyData.i).mp
  have he : ModuleCat.ofHom (concreteCycles φ) ≫ T.moduleCatLeftHomologyData.i=
      S.moduleCatLeftHomologyData.i ≫ φ.τ₂ := rfl
  rw [Category.assoc,T.moduleCatCyclesIso_hom_i,ShortComplex.cyclesMap_i,
    Category.assoc,he,← Category.assoc,S.moduleCatCyclesIso_hom_i]

theorem quotientMap_naturality :
    ShortComplex.homologyMap φ ≫ T.moduleCatHomologyIso.hom=
      S.moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (quotientMap φ) := by
  apply (cancel_epi S.homologyπ).mp
  have he : ModuleCat.ofHom (concreteCycles φ) ≫ T.moduleCatLeftHomologyData.π=
      S.moduleCatLeftHomologyData.π ≫ ModuleCat.ofHom (quotientMap φ) := rfl
  rw [← Category.assoc,ShortComplex.homologyπ_naturality,Category.assoc,
    T.π_moduleCatCyclesIso_hom,← Category.assoc,concreteCycles_naturality,
    Category.assoc,he,← Category.assoc,← S.π_moduleCatCyclesIso_hom,Category.assoc]

theorem quotientMap_naturality_apply (x : S.homology) :
    T.moduleCatHomologyIso.hom.hom ((ShortComplex.homologyMap φ).hom x)=
      quotientMap φ (S.moduleCatHomologyIso.hom.hom x) :=
  congrArg (fun f : S.homology ⟶ T.moduleCatLeftHomologyData.H ↦ f.hom x)
    (quotientMap_naturality φ)

theorem quotientMap_bijective_of_homologyMap
    (h : Function.Bijective (ShortComplex.homologyMap φ).hom) :
    Function.Bijective (quotientMap φ) := by
  let e := S.moduleCatHomologyIso.toLinearEquiv
  let f := T.moduleCatHomologyIso.toLinearEquiv
  have he : quotientMap φ=f.toLinearMap ∘ₗ (ShortComplex.homologyMap φ).hom ∘ₗ e.symm.toLinearMap := by
    ext x
    have hx := quotientMap_naturality_apply φ (e.symm x)
    change f ((ShortComplex.homologyMap φ).hom (e.symm x))=quotientMap φ (e (e.symm x)) at hx
    rw [LinearEquiv.apply_symm_apply] at hx
    exact hx.symm
  rw [he]
  exact f.bijective.comp (h.comp e.symm.bijective)

theorem quotientMap_surjective
    (hrep : ∀ x : T.g.hom.ker,∃ y : S.g.hom.ker,∃ b : T.X₁,
      T.f.hom b=φ.τ₂.hom y.val-x.val) : Function.Surjective (quotientMap φ) := by
  intro z
  obtain ⟨x,rfl⟩ := T.moduleCatToCycles.range.mkQ_surjective z
  obtain ⟨y,b,hb⟩ := hrep x
  refine ⟨Submodule.Quotient.mk y,?_⟩
  rw [quotientMap_mk]
  exact (Submodule.Quotient.eq _).mpr ⟨b,Subtype.ext hb⟩

theorem quotientMap_injective
    (hprim : ∀ x : S.g.hom.ker,(∃ b : T.X₁,T.f.hom b=φ.τ₂.hom x.val) →
      ∃ a : S.X₁,S.f.hom a=x.val) : Function.Injective (quotientMap φ) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨x,rfl⟩ := S.moduleCatToCycles.range.mkQ_surjective z
  have he : (Submodule.Quotient.mk (concreteCycles φ x) : T.moduleCatLeftHomologyData.H)=0 := hz
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  obtain ⟨a,ha⟩ := hprim x ⟨b,congrArg Subtype.val hb⟩
  change (Submodule.Quotient.mk x : S.moduleCatLeftHomologyData.H)=0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,Subtype.ext ha⟩

theorem homologyMap_bijective
    (hrep : ∀ x : T.g.hom.ker,∃ y : S.g.hom.ker,∃ b : T.X₁,
      T.f.hom b=φ.τ₂.hom y.val-x.val)
    (hprim : ∀ x : S.g.hom.ker,(∃ b : T.X₁,T.f.hom b=φ.τ₂.hom x.val) →
      ∃ a : S.X₁,S.f.hom a=x.val) : Function.Bijective (ShortComplex.homologyMap φ).hom := by
  let e := S.moduleCatHomologyIso.toLinearEquiv
  let f := T.moduleCatHomologyIso.toLinearEquiv
  have H : Function.Bijective (quotientMap φ) :=
    ⟨quotientMap_injective φ hprim,quotientMap_surjective φ hrep⟩
  have he : (ShortComplex.homologyMap φ).hom=f.symm.toLinearMap ∘ₗ quotientMap φ ∘ₗ e.toLinearMap := by
    ext x
    apply f.injective
    change f ((ShortComplex.homologyMap φ).hom x)=f (f.symm (quotientMap φ (e x)))
    rw [LinearEquiv.apply_symm_apply]
    exact quotientMap_naturality_apply φ x
  rw [he]
  exact f.symm.bijective.comp (H.comp e.bijective)

end ANNS.SubcomplexHomology
