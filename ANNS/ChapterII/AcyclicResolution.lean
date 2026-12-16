module

public import ANNS.ChapterII.AcyclicCokernel

/-! # ANNS II.3.47–49. Computation by any acyclic resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

open ResolutionCycles

/-- Exactness includes the augmentation. The resolution need not consist of injectives. -/
structure IsAcyclicResolution {A : C} (K : CochainComplex C ℕ) (a : A ⟶ K.X 0) : Prop where
  mono : Mono a
  first : ExactPair a (K.d 0 1)
  exact : ∀ i : ℕ, K.ExactAt (i+1)
  acyclic : ∀ i, definition_3_48 F (K.X i)

variable [PreservesFiniteLimits F] {A : C} {K : CochainComplex C ℕ}
    {a : A ⟶ K.X 0} (h : IsAcyclicResolution F K a)

namespace IsAcyclicResolution

def shiftStep (h : IsAcyclicResolution F K a) (i n : ℕ) :
    (F.rightDerived (n+1+1)).obj (K.cycles i) ≅
      (F.rightDerived (n+1)).obj (K.cycles (i+1)) :=
  (dimensionShift F (row_shortExact K i (h.exact i)) (h.acyclic i) (n+1) (Nat.succ_pos _)).symm

/-- Keep the target degree explicit so no transport is hidden inside a comparison map. -/
def shiftToFirst (h : IsAcyclicResolution F K a) :
    ∀ (n i j : ℕ), i + n = j →
      ((F.rightDerived (n+1)).obj (K.cycles i) ≅ (F.rightDerived 1).obj (K.cycles j))
  | 0, i, _, rfl => Iso.refl _
  | n+1, i, j, hij => shiftStep F h i n ≪≫
      shiftToFirst h n (i+1) j (by rw [Nat.add_right_comm]; exact hij)

def augmentation (h : IsAcyclicResolution F K a) : A ≅ K.cycles 0 :=
  augmentationIso K a h.mono h.first

end IsAcyclicResolution

/-- ANNS II.3.49, Stacks Tag 05TA. Dimension shifting works in arbitrary abelian
categories with enough injectives in the source. -/
def proposition_3_49 (h : IsAcyclicResolution F K a) (q : ℕ) :
    (F.rightDerived q).obj A ≅ (applied F K).homology q :=
  match q with
  | 0 => (F.rightDerivedZeroIsoSelf.app A) ≪≫ F.mapIso (h.augmentation F) ≪≫
      zeroCohomology F K
  | n+1 => (F.rightDerived (n+1)).mapIso (h.augmentation F) ≪≫
      h.shiftToFirst F n 0 n (Nat.zero_add n) ≪≫
      firstDerivedIso F K n (h.exact n) (h.acyclic n)

def proposition_3_49_independent {L : CochainComplex C ℕ} {b : A ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b) (q : ℕ) :
    (applied F K).homology q ≅ (applied F L).homology q :=
  (proposition_3_49 F h q).symm ≪≫ proposition_3_49 F k q

end ANNS.ChapterII
