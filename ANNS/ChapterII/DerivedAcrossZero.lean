module

public import ANNS.ChapterII.DerivedAcrossComparison

/-! # ANNS II.3.49, II.3.69. The original morphism is recovered in degree zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedAcross

universe c b d hc hb hd

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]

variable (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ D} [G.Additive]
    (α : F ⟶ A ⋙ G) {X Y : C} {Z W : B}
    {K L : CochainComplex C ℕ} {T U : CochainComplex B ℕ}
    {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0} {c : Z ⟶ T.X 0}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G T c)

omit [EnoughInjectives C] [EnoughInjectives B] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteLimits A] [PreservesFiniteColimits A] in
theorem lift_zero (I : InjectiveResolution X) (J : InjectiveResolution (A.obj X))
    (φ : applied A I.cocomplex ⟶ J.cocomplex) (hφ : A.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    I.toRightDerivedZero' F ≫ cyclesMap (link A α φ) 0 =
      α.app X ≫ J.toRightDerivedZero' G := by
  rw [← cancel_mono ((applied G J.cocomplex).iCycles 0),Category.assoc,cyclesMap_i,← Category.assoc,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles,Category.assoc,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  change F.map (I.ι.f 0) ≫ α.app (I.cocomplex.X 0) ≫ G.map (φ.f 0) =
    α.app X ≫ G.map (J.ι.f 0)
  rw [← hφ,G.map_comp,← Category.assoc,α.naturality,Category.assoc]
  rfl

theorem derived_zero (X : C) :
    F.toRightDerivedZero.app X ≫ (derived A α 0).app X =
      α.app X ≫ G.toRightDerivedZero.app (A.obj X) := by
  let I := injectiveResolution X
  let J := injectiveResolution (A.obj X)
  obtain ⟨φ,hφ⟩ := lift A (injective_acyclic F I) J
  rw [← cancel_mono (J.isoRightDerivedObj G 0).hom,Category.assoc,compare_link A α I J φ hφ,
    ← Category.assoc,DerivedSquare.to_zero I,Category.assoc,homologyπ_naturality,
    ← Category.assoc,lift_zero A α I J φ hφ,Category.assoc,Category.assoc,DerivedSquare.to_zero J]

theorem zero (X : C) :
    (derived A α 0).app X ≫ G.rightDerivedZeroIsoSelf.hom.app (A.obj X) =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X := by
  rw [← cancel_epi (F.toRightDerivedZero.app X),← Category.assoc,derived_zero,Category.assoc,
    CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,
    ← Category.assoc,CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,Category.id_comp]
  exact Category.comp_id (α.app X)

end ANNS.ChapterII.DerivedAcross
