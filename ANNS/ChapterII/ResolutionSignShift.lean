module

public import ANNS.ChapterII.ResolutionSignDerived

/-! # ANNS II.3.49 and A.1.5. The shift comparison for the row of cycles. -/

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

def cycleRow (K : CochainComplex C ℕ) (i : ℕ) (he : K.ExactAt (i+1)) : Row C :=
  ⟨row K i,row_shortExact K i he⟩

def unsigned (h : IsAcyclicResolution F K a) (n i j : ℕ) (e : i+n=j) :
    (F.rightDerived (n+1)).obj (K.cycles i) ⟶ (applied F K).homology (j+1) :=
  (h.shiftToFirst F n i j e).hom ≫ (firstDerivedIso F K j (h.exact j) (h.acyclic j)).hom

theorem unsigned_zero (i : ℕ) :
    connecting F K i (h.exact i) ≫ unsigned F h 0 i i rfl =
      (applied F K).homologyπ (i+1) := by
  simp only [unsigned, IsAcyclicResolution.shiftToFirst, Iso.refl_hom, Category.id_comp,
    firstDerived_characterization]

theorem unsigned_succ (n i j : ℕ) (e : i+(n+1)=j) :
    derivedBoundary F (row_shortExact K i (h.exact i)) (n+1) ≫ unsigned F h (n+1) i j e =
      unsigned F h n (i+1) j (by omega) := by
  change (h.shiftStep F i n).inv ≫ _ = _
  simp only [unsigned, IsAcyclicResolution.shiftToFirst, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

omit [PreservesFiniteLimits F] in
theorem replace_left (S : Row C) (n j : ℕ) (e : i+n=j)
    (J : InjectiveResolution S.val.X₁) (b : Lift J.cocomplex K i)
    (t : S.val.X₂ ⟶ K.X i) [Injective (K.X i)]
    (hb : J.ι.f 0 ≫ b.f 0 i rfl = S.val.f ≫ t) :
    ∃ (b' : Lift (left S).cocomplex K i), Nonempty (Extension b' t) ∧
      (J.isoRightDerivedObj F (n+1)).hom ≫ (b.map F).onH n j e =
      ((left S).isoRightDerivedObj F (n+1)).hom ≫ (b'.map F).onH n j e := by
  let φ := InjectiveResolution.desc (𝟙 S.val.X₁) J (left S)
  have hφ : (left S).ι.f 0 ≫ φ.f 0 = 𝟙 _ ≫ J.ι.f 0 := by simp [φ]
  have he : (left S).ι.f 0 ≫ (b.pre φ).f 0 i rfl = S.val.f ≫ t := by
    change (left S).ι.f 0 ≫ φ.f 0 ≫ _ = _
    rw [← Category.assoc,hφ,Category.id_comp,hb]
  refine ⟨b.pre φ,⟨extend _ _ he⟩,?_⟩
  have hn := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 S.val.X₁) (left S) J φ hφ F (n+1)
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at hn
  rw [hn,b.onH_pre,Category.assoc]
  rfl

variable {F} {he : K.ExactAt (i+1)}
    {b : Lift (left (cycleRow K i he)).cocomplex K i}
    (u : Extension b (𝟙 (K.X i)))

theorem Extension.step_augmentation :
    (right (cycleRow K i he)).ι.f 0 ≫ u.step.f 0 (i+1) rfl = K.iCycles (i+1) := by
  have := toCycles_epi K i he
  rw [← cancel_epi (K.toCycles i (i+1)),toCycles_i]
  exact u.step_start.trans (Category.id_comp _)

variable (F)

include u in
theorem Extension.degree_one :
    connecting F K i he ≫ ((left (cycleRow K i he)).isoRightDerivedObj F 1).hom ≫
        (b.map F).onH 0 i rfl =
      -(applied F K).homologyπ (i+1) := by
  have hz := u.step_cycles F (𝟙 (K.cycles (i+1))) (by
    change K.toCycles i (i+1) ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.id_comp, toCycles_i])
  erw [F.map_id (K.cycles (i+1)),Category.id_comp] at hz
  unfold connecting
  rw [Category.assoc,u.degree_zero F, ← Category.assoc ((right _).toRightDerivedZero' F),
    hz, Preadditive.comp_neg, Iso.inv_hom_id_assoc]

end ANNS.ChapterII.ResolutionSign
