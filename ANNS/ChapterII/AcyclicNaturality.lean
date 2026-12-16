module

public import ANNS.ChapterII.CokernelNaturality

/-! # ANNS II.3.47–49. Naturality for maps of augmented acyclic resolutions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

open HomologicalComplex ResolutionCycles
variable [PreservesFiniteLimits F]
variable {K L : CochainComplex C ℕ} {A B : C} {a : A ⟶ K.X 0} {b : B ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (φ : K ⟶ L)

/-- Any compatible cochain map gives the same morphism under the comparison. -/
theorem proposition_3_49_naturality (f : A ⟶ B) (hφ : a ≫ φ.f 0 = f ≫ b) (q : ℕ) :
    (F.rightDerived q).map f ≫ (proposition_3_49 F k q).hom =
      (proposition_3_49 F h q).hom ≫ homologyMap (appliedMap F φ) q := by
  cases q with
  | zero =>
    simp only [proposition_3_49, Iso.trans_hom, Iso.app_hom, Category.assoc,
      CategoryTheory.Functor.mapIso_hom]
    rw [NatTrans.naturality_assoc, ← F.map_comp_assoc, augmentation_natural F h k φ f hφ,
      F.map_comp, Category.assoc, zero_natural]
  | succ n =>
    simp only [proposition_3_49, Iso.trans_hom, Category.assoc, CategoryTheory.Functor.mapIso_hom]
    rw [← CategoryTheory.Functor.map_comp_assoc, augmentation_natural F h k φ f hφ,
      CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc
        ((F.rightDerived (n+1)).map (cyclesMap φ 0)),
      shiftToFirst_natural F h k φ, Category.assoc, firstDerived_natural F h k φ]

end ANNS.ChapterII
