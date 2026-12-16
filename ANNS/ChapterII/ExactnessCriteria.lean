module

public import ANNS.ChapterII.SplitAdditivity

/-! # ANNS II.3.38–39. Exactness criteria for arbitrary functors of abelian categories -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D)

abbrev LeftExact : Prop := PreservesFiniteLimits F
abbrev RightExact : Prop := PreservesFiniteColimits F
def ExactFunctor : Prop := LeftExact F ∧ RightExact F

theorem remark_3_39_left [PreservesFiniteLimits F] : F.Additive :=
  F.additive_of_preserves_binary_products

theorem remark_3_39_right [PreservesFiniteColimits F] : F.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact F.additive_of_preservesBinaryBiproducts

theorem exactImage_iff [F.PreservesZeroMorphisms] (S : ShortComplex C) :
    ExactImage F S ↔ (S.map F).Exact :=
  ⟨fun ⟨_,h⟩ ↦ h, fun h ↦ ⟨(S.map F).zero,h⟩⟩

theorem definition_3_38_left :
    LeftExact F ↔ ∀ S : ShortComplex C, S.ShortExact → ExactImage F S ∧ Mono (F.map S.f) := by
  constructor
  · intro h
    have := remark_3_39_left F
    simpa only [exactImage_iff] using
      (F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp h)
  · intro h
    have := remark_3_39_split F fun X Y ↦ (h _ (standardSplit_shortExact X Y)).1
    apply F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mpr
    simpa only [exactImage_iff] using h

theorem definition_3_38_right :
    RightExact F ↔ ∀ S : ShortComplex C, S.ShortExact → ExactImage F S ∧ Epi (F.map S.g) := by
  constructor
  · intro h
    have := remark_3_39_right F
    simpa only [exactImage_iff] using
      (F.preservesFiniteColimits_iff_forall_exact_map_and_epi.mp h)
  · intro h
    have := remark_3_39_split F fun X Y ↦ (h _ (standardSplit_shortExact X Y)).1
    apply F.preservesFiniteColimits_iff_forall_exact_map_and_epi.mpr
    simpa only [exactImage_iff] using h

theorem definition_3_38 :
    ExactFunctor F ↔ ∀ S : ShortComplex C, S.ShortExact →
      ExactImage F S ∧ Mono (F.map S.f) ∧ Epi (F.map S.g) := by
  rw [ExactFunctor, definition_3_38_left, definition_3_38_right]
  exact ⟨fun h S hs ↦ ⟨(h.1 S hs).1,(h.1 S hs).2,(h.2 S hs).2⟩,
    fun h ↦ ⟨fun S hs ↦ ⟨(h S hs).1,(h S hs).2.1⟩,
      fun S hs ↦ ⟨(h S hs).1,(h S hs).2.2⟩⟩⟩

theorem definition_3_38_shortExact [F.PreservesZeroMorphisms] :
    ExactFunctor F ↔ ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact := by
  rw [definition_3_38]
  simp only [exactImage_iff]
  exact ⟨fun h S hs ↦ { exact := (h S hs).1, mono_f := (h S hs).2.1, epi_g := (h S hs).2.2 },
    fun h S hs ↦ ⟨(h S hs).exact,(h S hs).mono_f,(h S hs).epi_g⟩⟩

end ANNS.ChapterII
