module

public import ANNS.ChapterII.DerivedAcrossTransform

/-! # ANNS II.3.49, II.3.69. Evaluate the transformation on any comparison into an injective resolution. -/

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

theorem compare (f : X ⟶ Y) (g : A.obj Y ⟶ Z) (J : InjectiveResolution Z)
    (φ : applied A K ⟶ J.cocomplex) (hφ : A.map a ≫ φ.f 0 = A.map f ≫ g ≫ J.ι.f 0) (q : ℕ) :
    (F.rightDerived q).map f ≫ component A α Y q ≫ (G.rightDerived q).map g ≫
        (J.isoRightDerivedObj G q).hom =
      (canonical F h q).hom ≫ homologyMap (link A α φ) q := by
  let I := injectiveResolution Y
  let L := injectiveResolution (A.obj Y)
  let H := injectiveResolution X
  obtain ⟨u,hu⟩ := lift_resolution h.mono h.first h.exact H
  let r := u ≫ InjectiveResolution.desc f I H
  have hr : a ≫ r.f 0 = f ≫ I.ι.f 0 := by
    rw [show r.f 0 = _ from HomologicalComplex.comp_f _ _ _,← Category.assoc,hu,
      InjectiveResolution.desc_commutes_zero]
  let s := (lift A (injective_acyclic F I) L).choose
  have hs : A.map (I.ι.f 0) ≫ s.f 0 = L.ι.f 0 :=
    (lift A (injective_acyclic F I) L).choose_spec
  let t := InjectiveResolution.desc g J L
  have ht : L.ι.f 0 ≫ t.f 0 = g ≫ J.ι.f 0 := InjectiveResolution.desc_commutes_zero _ _ _
  have he : A.map a ≫ (appliedMap A r ≫ s ≫ t).f 0 = A.map a ≫ φ.f 0 := by
    change A.map a ≫ A.map (r.f 0) ≫ s.f 0 ≫ t.f 0 = _
    rw [← Category.assoc,← A.map_comp,hr,A.map_comp,Category.assoc,
      ← Category.assoc (A.map (I.ι.f 0)),hs,ht,hφ]
  have h₁ := canonical_naturality F h (injective_acyclic F I) r f hr q
  have h₂ := canonical_naturality G (injective_acyclic G L) (injective_acyclic G J) t g ht q
  rw [canonical_injective] at h₁
  rw [canonical_injective,canonical_injective] at h₂
  change _ ≫ ((I.isoRightDerivedObj F q).hom ≫ homologyMap (link A α s) q ≫
      (L.isoRightDerivedObj G q).inv) ≫ _ ≫ _ = _
  rw [h₂,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,h₁,
    Category.assoc,← homologyMap_comp,← homologyMap_comp,link_natural,link_unique A α h J _ φ he]

theorem component_natural (f : X ⟶ Y) (q : ℕ) :
    (F.rightDerived q).map f ≫ component A α Y q =
      component A α X q ≫ (G.rightDerived q).map (A.map f) := by
  let I := injectiveResolution X
  let J := injectiveResolution (A.obj Y)
  let L := injectiveResolution (A.obj X)
  let hi := injective_acyclic F I
  obtain ⟨s,hs⟩ := lift A hi L
  let t := s ≫ InjectiveResolution.desc (A.map f) J L
  have ht : A.map (I.ι.f 0) ≫ t.f 0 = A.map f ≫ J.ι.f 0 := by
    rw [show t.f 0 = _ from HomologicalComplex.comp_f _ _ _,← Category.assoc,hs,
      InjectiveResolution.desc_commutes_zero]
  have h₁ := compare A α hi f (𝟙 _) J t (by rw [Category.id_comp]; exact ht) q
  have h₂ := compare A α hi (𝟙 _) (A.map f) J t
    (by rw [A.map_id,Category.id_comp]; exact ht) q
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h₁ h₂
  rw [← cancel_mono (J.isoRightDerivedObj G q).hom,Category.assoc,Category.assoc]
  exact h₁.trans h₂.symm

def derived (q : ℕ) : F.rightDerived q ⟶ A ⋙ G.rightDerived q where
  app X := component A α X q
  naturality _ _ f := component_natural A α f q

theorem compare_link (I : InjectiveResolution X) (J : InjectiveResolution (A.obj X))
    (φ : applied A I.cocomplex ⟶ J.cocomplex) (hφ : A.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) (q : ℕ) :
    (derived A α q).app X ≫ (J.isoRightDerivedObj G q).hom =
      (I.isoRightDerivedObj F q).hom ≫ homologyMap (link A α φ) q := by
  have h₁ := compare A α (injective_acyclic F I) (𝟙 _) (𝟙 _) J φ
    (by rw [A.map_id,Category.id_comp,Category.id_comp,hφ]) q
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,
    Category.id_comp,canonical_injective] at h₁
  exact h₁

end ANNS.ChapterII.DerivedAcross
