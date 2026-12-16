module

public import ANNS.ChapterII.HomExtBoundary

/-! # ANNS II.3.47, II.3.61, II.3.108. Dimension shifting compares Yoneda Ext and sheaf cohomology in every degree. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomExt

open Modules InternalHom SheafModules
open OrderedCech OrderedCech.Comparison CategoryTheory.Abelian
attribute [local instance] ANNS.ChapterII.sections_additive has_ext enough
universe u
variable {X : RingedSpace.{u}} {L M N P : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} {n : ℕ} (hm : FiniteLocallyFree M)

theorem send_zero (N : Modules.Mod X) : Function.Bijective (send hm N 0) := by
  have h : (send hm N 0) ∘ (Ext.mk₀ : (M ⟶ N) → Ext.{u} M N 0) =
      (atTop M N).symm ∘ (globals M N) := funext (send_mk hm)
  rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective M N),h]
  exact (atTop M N).symm.bijective.comp (globals M N).bijective

theorem step (h : C.ShortExact) [Injective C.X₂]
    (h₂ : Function.Bijective (send hm C.X₂ n)) (h₃ : Function.Bijective (send hm C.X₃ n)) :
    Function.Bijective (send hm C.X₁ (n+1)) := by
  have hs := post_exact (framed hm) h
  have : Injective (C.map (functor M)).X₂ := injective hm _
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨z,rfl⟩ := Ext.covariant_sequence_exact₁ M h x (Ext.eq_zero_of_injective _) rfl
    rw [send_delta] at hx
    obtain ⟨b,hb⟩ := connectingS_kernel (Underlying.forgetExact hs) _ hx
    obtain ⟨t,rfl⟩ := h₂.2 b
    have he : t.comp (Ext.mk₀ C.g) (add_zero n) = z := h₃.1 ((send_map hm C.g t).trans hb)
    rw [← he, Ext.comp_assoc_of_second_deg_zero,h.comp_extClass,Ext.comp_zero]
  · intro y
    obtain ⟨z,hz⟩ := Underlying.onto' hs n y
    obtain ⟨t,rfl⟩ := h₃.2 z
    exact ⟨_,(send_delta hm h t).trans hz⟩

theorem bijective (N : Modules.Mod X) (n : ℕ) : Function.Bijective (send hm N n) := by
  induction n generalizing N with
  | zero => exact send_zero hm N
  | succ n ih => exact step hm (Underlying.short N) (ih _) (ih _)

end ANNS.ChapterII.Ringed.HomExt
