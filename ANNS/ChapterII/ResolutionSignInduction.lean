module

public import ANNS.ChapterII.ResolutionSignShift

/-! # ANNS II.3.49 and A.1.5. The triangular sign in every degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionSign

universe u v w z

open HomologicalComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {I J K L : CochainComplex C ℕ} {i : ℕ}

open Horseshoe ResolutionCycles
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A : C} {a : A ⟶ K.X 0} (h : IsAcyclicResolution F K a)

/-- For a map into the shifted tail of an injective resolution, the comparison
obtained from the lift is the iterated dimension shift times the triangular sign. -/
theorem shifted (hi : ∀ i, Injective (K.X i)) (n i j : ℕ) (e : i+n=j)
    (J : InjectiveResolution (K.cycles i)) (b : Lift J.cocomplex K i)
    (hb : J.ι.f 0 ≫ b.f 0 i rfl = K.iCycles i) :
    (J.isoRightDerivedObj F (n+1)).hom ≫ (b.map F).onH n j e =
      sign (n+1) • unsigned F h n i j e := by
  induction n generalizing i with
  | zero =>
    subst j
    let S := cycleRow K i (h.exact i)
    have := hi i
    obtain ⟨b',⟨u⟩,hm⟩ := replace_left F S 0 i (i := i) rfl J b (𝟙 (K.X i))
      (hb.trans (Category.comp_id _).symm)
    have := connecting_epi F K i (h.exact i) (h.acyclic i)
    erw [hm, ← cancel_epi (connecting F K i (h.exact i)),
      Preadditive.comp_zsmul, unsigned_zero, u.degree_one F, show sign (0+1) = -1 by rfl,
      neg_one_smul]
  | succ n ih =>
    let S := cycleRow K i (h.exact i)
    have := hi i
    obtain ⟨b',⟨u⟩,hm⟩ := replace_left F S (n+1) j e J b (𝟙 (K.X i))
      (hb.trans (Category.comp_id _).symm)
    have hi' := ih (i+1) (by omega) (right S) u.step u.step_augmentation
    have hδ := dimensionShift_isIso F (row_shortExact K i (h.exact i))
      (h.acyclic i) (n+1) (Nat.succ_pos _)
    have hu := u.positive F n j e
    rw [hi', smul_smul, ← sign_succ] at hu
    rw [hm, ← cancel_epi (derivedBoundary F (row_shortExact K i (h.exact i)) (n+1)),
      Preadditive.comp_zsmul, unsigned_succ]
    exact hu

end ANNS.ChapterII.ResolutionSign
