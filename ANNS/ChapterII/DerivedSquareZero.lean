module

public import ANNS.ChapterII.DerivedSquareLink

/-! # ANNS II.3.49, II.3.74. Agreement with the given isomorphism before deriving. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]
variable (A : C ⥤ B) [A.Additive]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ E} [G.Additive]
    (α : F ≅ A ⋙ G ⋙ P) {K L : CochainComplex C ℕ}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    {X Y : C} {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (h' : IsAcyclicResolution G (applied A K) (A.map a))
    (k' : IsAcyclicResolution G (applied A L) (A.map b))

variable [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    (ha : ∀ I : C, Injective I → definition_3_48 G (A.obj I))

omit [EnoughInjectives C] [EnoughInjectives B] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteLimits A] [PreservesFiniteColimits A] in
theorem lift_zero (I : InjectiveResolution X) (J : InjectiveResolution (A.obj X))
    (φ : applied A I.cocomplex ⟶ J.cocomplex) (hφ : A.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    I.toRightDerivedZero' F ≫ cyclesMap (link A P α φ) 0 ≫
      (cycleIso P (applied G J.cocomplex) 0).hom =
      α.hom.app X ≫ P.map (J.toRightDerivedZero' G) := by
  rw [← cancel_mono (P.map ((applied G J.cocomplex).iCycles 0)),Category.assoc,
    Category.assoc,cycles_i,cyclesMap_i,← Category.assoc,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles,Category.assoc,← P.map_comp,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  change F.map (I.ι.f 0) ≫ α.hom.app (I.cocomplex.X 0) ≫ P.map (G.map (φ.f 0)) =
    α.hom.app X ≫ P.map (G.map (J.ι.f 0))
  rw [← hφ,G.map_comp,P.map_comp,← Category.assoc,α.hom.naturality,Category.assoc]
  rfl

omit [PreservesFiniteLimits F] in
theorem to_zero (I : InjectiveResolution X) :
    F.toRightDerivedZero.app X ≫ (I.isoRightDerivedObj F 0).hom =
      I.toRightDerivedZero' F ≫ (applied F I.cocomplex).homologyπ 0 := by
  simp only [I.toRightDerivedZero_eq F,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem derived_zero (X : C) :
    F.toRightDerivedZero.app X ≫ (derived A P α ha 0).hom.app X =
      α.hom.app X ≫ P.map (G.toRightDerivedZero.app (A.obj X)) := by
  let I := injectiveResolution X
  let J := injectiveResolution (A.obj X)
  have hI := onInjective A ha I
  obtain ⟨φ,hφ⟩ := lift_resolution hI.mono hI.first hI.exact J
  rw [← cancel_mono (P.map (J.isoRightDerivedObj G 0).hom),Category.assoc,
    compare_link A P α ha I J φ hφ,← Category.assoc,to_zero I,
    Category.assoc,← Category.assoc ((applied F I.cocomplex).homologyπ 0),homologyπ_naturality,
    Category.assoc,cycles_π,← Category.assoc (cyclesMap _ _),← Category.assoc,
    lift_zero A P α I J φ hφ]
  rw [Category.assoc,← P.map_comp,Category.assoc (α.hom.app X),← P.map_comp,to_zero J]

theorem zero (X : C) :
    (derived A P α ha 0).hom.app X ≫ P.map (G.rightDerivedZeroIsoSelf.hom.app (A.obj X)) =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ α.hom.app X := by
  rw [← cancel_epi (F.toRightDerivedZero.app X),← Category.assoc,derived_zero,Category.assoc,
    ← P.map_comp,CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,
    P.map_id,← Category.assoc (F.toRightDerivedZero.app X),
    CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,Category.id_comp]
  exact Category.comp_id (α.hom.app X)

end ANNS.ChapterII.DerivedSquare
