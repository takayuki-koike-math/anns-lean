module

public import ANNS.ChapterII.ResolutionSignExtension

/-! # ANNS II.3.49 and A.1.5. Cycle representatives of a connecting homomorphism. -/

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

theorem δ_lifts (T : ShortComplex (CochainComplex D ℕ)) (hT : T.ShortExact) (n : ℕ)
    (s : T.X₃.X n ⟶ T.X₂.X n) (hs : s ≫ T.g.f n = 𝟙 _)
    (r : T.X₂.X (n+1) ⟶ T.X₁.X (n+1)) (s' : T.X₃.X (n+1) ⟶ T.X₂.X (n+1))
    (hid : r ≫ T.f.f (n+1) + T.g.f (n+1) ≫ s' = 𝟙 _) :
    ∃ (x₂ : T.X₃.cycles n ⟶ T.X₂.X n) (x₁ : T.X₃.cycles n ⟶ T.X₁.cycles (n+1)),
      x₂ ≫ T.g.f n = T.X₃.iCycles n ∧
      x₁ ≫ T.X₁.iCycles (n+1) ≫ T.f.f (n+1) = x₂ ≫ T.X₂.d n (n+1) ∧
      T.X₃.homologyπ n ≫ hT.δ n (n+1) rfl = x₁ ≫ T.X₁.homologyπ (n+1) := by
  let x₂ := T.X₃.iCycles n ≫ s
  have hx₂ : x₂ ≫ T.g.f n = T.X₃.iCycles n := by
    unfold x₂
    rw [Category.assoc, hs, Category.comp_id]
  let u := x₂ ≫ T.X₂.d n (n+1) ≫ r
  have hu : u ≫ T.f.f (n+1) = x₂ ≫ T.X₂.d n (n+1) := by
    unfold u
    rw [Category.assoc x₂, Category.assoc (T.X₂.d n (n+1)), eq_sub_iff_add_eq.mpr hid,
      Preadditive.comp_sub, Category.comp_id, ← Category.assoc (T.X₂.d n (n+1)), ← T.g.comm,
      Category.assoc (T.g.f n), Preadditive.comp_sub, ← Category.assoc x₂ (T.g.f n), hx₂,
      ← Category.assoc (T.X₃.iCycles n), iCycles_d, zero_comp, sub_zero]
  have hz : u ≫ T.X₁.d (n+1) (n+1+1) = 0 := by
    have := hT.mono_f
    rw [← cancel_mono (T.f.f (n+1+1)), Category.assoc, ← T.f.comm, ← Category.assoc, hu,
      Category.assoc, d_comp_d, comp_zero, zero_comp]
  refine ⟨x₂, T.X₁.liftCycles u _ (by simp) hz, hx₂, ?_, ?_⟩
  · rw [liftCycles_i_assoc,hu]
  · have hi : T.X₃.liftCycles (T.X₃.iCycles n) (n+1) (by simp) (iCycles_d _ _ _) = 𝟙 _ := by
      rw [← cancel_mono (T.X₃.iCycles n),liftCycles_i, Category.id_comp]
    have hd := hT.δ_eq n (n+1) rfl _ (iCycles_d _ _ _) x₂ hx₂ u hu (n+1+1) (by simp)
    rw [hi, Category.id_comp] at hd
    exact hd

open Horseshoe
variable [EnoughInjectives C] (S : Row C) (F : C ⥤ D) [F.Additive]

theorem representatives (n : ℕ) :
    ∃ (x₂ : (imageSequence F S).X₃.cycles n ⟶ (imageSequence F S).X₂.X n)
      (x₁ : (imageSequence F S).X₃.cycles n ⟶ (imageSequence F S).X₁.cycles (n+1)),
      x₂ ≫ F.map ((second S).f n) = (imageSequence F S).X₃.iCycles n ∧
      x₁ ≫ (imageSequence F S).X₁.iCycles (n+1) ≫ F.map ((first S).f (n+1)) =
        x₂ ≫ F.map ((middle S).cocomplex.d n (n+1)) ∧
      (imageSequence F S).X₃.homologyπ n ≫ (image_shortExact S F).δ n (n+1) rfl =
        x₁ ≫ (imageSequence F S).X₁.homologyπ (n+1) :=
  δ_lifts _ (image_shortExact S F) n (F.map (sectionMap S n)) ((term_split S n).some.map F).s_g
    (F.map (retraction S (n+1))) (F.map (sectionMap S (n+1))) ((term_split S (n+1)).some.map F).id

end ANNS.ChapterII.ResolutionSign
