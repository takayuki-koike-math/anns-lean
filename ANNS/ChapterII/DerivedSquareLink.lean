module

public import ANNS.ChapterII.DerivedSquareDerived
public import ANNS.ChapterII.DerivedSquareBoundary

/-! # ANNS II.3.49, II.3.74. Compare through arbitrary injective resolutions on both sides. -/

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

abbrev link {T : CochainComplex B ℕ} (φ : applied A K ⟶ T) :
    applied F K ⟶ applied P (applied G T) :=
  DerivedChange.cochain α.hom K ≫ appliedMap P (appliedMap G φ)

omit [EnoughInjectives C] [EnoughInjectives B] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteLimits A] [PreservesFiniteColimits A] in
theorem transport_link {T : CochainComplex B ℕ} (φ : applied A K ⟶ T) (q : ℕ) :
    (transport A P α K q).hom ≫ P.map (homologyMap (appliedMap G φ) q) =
      homologyMap (link A P α φ) q ≫ (classIso P (applied G T) q).hom := by
  let ψ := appliedMap G φ
  have h₂ : homologyMap (appliedMap P ψ) q ≫ (classIso P (applied G T) q).hom =
      (classIso P (applied G (applied A K)) q).hom ≫ P.map (homologyMap ψ q) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ q).map ψ) P
  rw [link,homologyMap_comp,Category.assoc,h₂]
  exact Category.assoc _ _ _

theorem compare_link (I : InjectiveResolution X) (J : InjectiveResolution (A.obj X))
    (φ : applied A I.cocomplex ⟶ J.cocomplex)
    (hφ : A.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) (q : ℕ) :
    (derived A P α ha q).hom.app X ≫ P.map (J.isoRightDerivedObj G q).hom =
      (I.isoRightDerivedObj F q).hom ≫ homologyMap (link A P α φ) q ≫
        (classIso P (applied G J.cocomplex) q).hom := by
  have eh := injective_acyclic F I
  have ek := onInjective A ha I
  rw [← Iso.app_hom,derived_eq (X := X) A P α eh ek ha,← canonical_lift G ek J φ hφ q,P.map_comp,
    ← Category.assoc,comparison_eq,canonical_injective,Category.assoc,transport_link]

end ANNS.ChapterII.DerivedSquare
