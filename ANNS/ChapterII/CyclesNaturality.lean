module

public import ANNS.ChapterII.AcyclicResolution

/-! # ANNS II.3.47–49. Naturality of the maps on cycles and the dimension shifts -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

open HomologicalComplex

namespace ResolutionCycles

variable {K L : CochainComplex C ℕ} {A B : C} {a : A ⟶ K.X 0} {b : B ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (φ : K ⟶ L)

def rowMap (i : ℕ) : row K i ⟶ row L i where
  τ₁ := cyclesMap φ i
  τ₂ := φ.f i
  τ₃ := cyclesMap φ (i+1)
  comm₁₂ := cyclesMap_i _ _
  comm₂₃ := by
    change _ ≫ L.toCycles i (i+1) = K.toCycles i (i+1) ≫ _
    rw [← cancel_mono (L.iCycles (i+1)), Category.assoc, Category.assoc, toCycles_i,
      cyclesMap_i, ← Category.assoc, toCycles_i, φ.comm]

include h k in
theorem augmentation_natural (f : A ⟶ B) (hφ : a ≫ φ.f 0 = f ≫ b) :
    f ≫ (k.augmentation F).hom = (h.augmentation F).hom ≫ cyclesMap φ 0 := by
  rw [← cancel_mono (L.iCycles 0), Category.assoc, Category.assoc, cyclesMap_i, ← Category.assoc
    (h.augmentation F).hom]
  simpa only [IsAcyclicResolution.augmentation,augmentationIso,asIso_hom,liftCycles_i] using hφ.symm

theorem shiftStep_natural (i n : ℕ) :
    (F.rightDerived (n+1+1)).map (cyclesMap φ i) ≫ (k.shiftStep F i n).hom =
      (h.shiftStep F i n).hom ≫ (F.rightDerived (n+1)).map (cyclesMap φ (i+1)) := by
  rw [← cancel_epi (h.shiftStep F i n).inv, ← cancel_mono (k.shiftStep F i n).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact proposition_3_47_iii_naturality F (row_shortExact K i (h.exact i))
    (row_shortExact L i (k.exact i)) (rowMap φ i) (n+1)

theorem shiftToFirst_natural (n i j : ℕ) (hij : i + n = j) :
    (F.rightDerived (n+1)).map (cyclesMap φ i) ≫ (k.shiftToFirst F n i j hij).hom =
      (h.shiftToFirst F n i j hij).hom ≫ (F.rightDerived 1).map (cyclesMap φ j) := by
  induction n generalizing i with
  | zero => subst j; simp [IsAcyclicResolution.shiftToFirst]
  | succ n ih =>
    have eq : i + 1 + n = j := by rw [Nat.add_right_comm]; exact hij
    simp only [IsAcyclicResolution.shiftToFirst, Iso.trans_hom]
    rw [← Category.assoc, shiftStep_natural F h k φ i n, Category.assoc, ih _ eq, Category.assoc]

end ResolutionCycles

end ANNS.ChapterII
