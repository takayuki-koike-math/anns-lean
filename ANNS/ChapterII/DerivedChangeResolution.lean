module

public import ANNS.ChapterII.DerivedChangeCycles

/-! # ANNS II.3.47–49. Comparison on a common acyclic resolution for any natural transformation. -/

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


variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G K a)

theorem rightDerived_zero (A : C) :
    (NatTrans.rightDerived α 0).app A ≫ G.rightDerivedZeroIsoSelf.hom.app A =
      F.rightDerivedZeroIsoSelf.hom.app A ≫ α.app A := by
  rw [← cancel_epi (F.toRightDerivedZero.app A),← Category.assoc,zero,Category.assoc,
    CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,← Category.assoc,
    CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,Category.id_comp,Category.comp_id]

/-- II.3.49 with a change of the functor of sections. Both acyclicity hypotheses
are termwise. The comparison is for mathlib's actual derived natural transformation. -/
theorem proposition_3_49_change (q : ℕ) :
    (NatTrans.rightDerived α q).app A ≫ (proposition_3_49 G k q).hom =
      (proposition_3_49 F h q).hom ≫ homologyMap (cochain α K) q := by
  have eq : (k.augmentation G).hom = (h.augmentation F).hom := rfl
  cases q with
  | zero =>
    simp only [proposition_3_49,Iso.trans_hom,Iso.app_hom,Category.assoc,
      CategoryTheory.Functor.mapIso_hom,eq]
    rw [← Category.assoc,rightDerived_zero,Category.assoc,← NatTrans.naturality_assoc,
      zero_natural]
  | succ n =>
    simp only [proposition_3_49,Iso.trans_hom,Category.assoc,CategoryTheory.Functor.mapIso_hom,eq]
    rw [← NatTrans.naturality_assoc,← Category.assoc
      ((NatTrans.rightDerived α (n+1)).app (K.cycles 0)),shiftToFirst_natural α h k,
      Category.assoc,firstDerived_natural α h k]

end ANNS.ChapterII.DerivedChange
