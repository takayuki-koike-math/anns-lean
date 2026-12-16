module

public import ANNS.ChapterII.AcyclicNaturality

/-! # ANNS II.3.47–49. Naturality of the boundary in an additive functor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedChange

universe u v w z

open HomologicalComplex ResolutionCycles
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) {A : C} {K : CochainComplex C ℕ} {a : A ⟶ K.X 0}


abbrev cochain (K : CochainComplex C ℕ) : applied F K ⟶ applied G K :=
  (NatTrans.mapHomologicalComplex α _).app K

theorem compare (I : InjectiveResolution A) (n : ℕ) :
    (NatTrans.rightDerived α n).app A ≫ (I.isoRightDerivedObj G n).hom =
      (I.isoRightDerivedObj F n).hom ≫ homologyMap (cochain α I.cocomplex) n := by
  rw [InjectiveResolution.rightDerived_app_eq α I,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  rfl

theorem zero (A : C) :
    F.toRightDerivedZero.app A ≫ (NatTrans.rightDerived α 0).app A =
      α.app A ≫ G.toRightDerivedZero.app A := by
  let I := injectiveResolution A
  have h : I.toRightDerivedZero' F ≫ cyclesMap (cochain α I.cocomplex) 0 =
      α.app A ≫ I.toRightDerivedZero' G := by
    rw [← cancel_mono ((applied G I.cocomplex).iCycles 0),Category.assoc,cyclesMap_i,
      ← Category.assoc,InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      Category.assoc,InjectiveResolution.toRightDerivedZero'_comp_iCycles]
    exact α.naturality _
  rw [← cancel_mono (I.isoRightDerivedObj G 0).hom,Category.assoc,compare,
    I.toRightDerivedZero_eq F,I.toRightDerivedZero_eq G]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  exact (congrArg (I.toRightDerivedZero' F ≫ ·)
    (homologyπ_naturality (cochain α I.cocomplex) 0)).trans
    (by rw [← Category.assoc,h,Category.assoc]; rfl)

open Horseshoe

def image (S : Row C) : imageSequence F S ⟶ imageSequence G S :=
  ShortComplex.homMk (cochain α _) (cochain α _) (cochain α _)
    ((NatTrans.mapHomologicalComplex α _).naturality _).symm
    ((NatTrans.mapHomologicalComplex α _).naturality _).symm

theorem boundary (S : Row C) (n : ℕ) :
    Horseshoe.boundary F S n ≫ (NatTrans.rightDerived α (n+1)).app S.val.X₁ =
      (NatTrans.rightDerived α n).app S.val.X₃ ≫ Horseshoe.boundary G S n := by
  have hl : (NatTrans.rightDerived α (n+1)).app S.val.X₁ ≫ (compareLeft G S (n+1)).hom =
      (compareLeft F S (n+1)).hom ≫ homologyMap (image α S).τ₁ (n+1) :=
    compare α (left S) _
  have hr : (NatTrans.rightDerived α n).app S.val.X₃ ≫ (compareRight G S n).hom =
      (compareRight F S n).hom ≫ homologyMap (image α S).τ₃ n :=
    compare α (right S) _
  rw [← cancel_mono (compareLeft G S (n+1)).hom,Category.assoc,hl,
    ← Category.assoc,compare_boundary,Category.assoc,
    HomologySequence.δ_naturality (image α S) (image_shortExact S F) (image_shortExact S G)
      n (n+1) rfl,Category.assoc,compare_boundary,← Category.assoc,← Category.assoc,hr]

theorem derived (S : ShortComplex C) (h : S.ShortExact) (n : ℕ) :
    derivedBoundary F h n ≫ (NatTrans.rightDerived α (n+1)).app S.X₁ =
      (NatTrans.rightDerived α n).app S.X₃ ≫ derivedBoundary G h n :=
  boundary α ⟨S,h⟩ n

theorem connecting (S : ShortComplex C) (h : S.ShortExact) :
    connectingZero F h ≫ (NatTrans.rightDerived α 1).app S.X₁ =
      α.app S.X₃ ≫ connectingZero G h := by
  unfold connectingZero
  rw [Category.assoc,derived,← Category.assoc,zero,Category.assoc]

end ANNS.ChapterII.DerivedChange
