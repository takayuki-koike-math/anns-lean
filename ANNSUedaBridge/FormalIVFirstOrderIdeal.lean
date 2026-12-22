module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-! # ANNS IV.2.16. Nakayama for first-order ideal generators -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {A C : Type} [CommRing A] [CommRing C]

theorem onto_kernel (f : A →+* C) (hf : Surjective f) {T : Type} [CommRing T] (g : C →+* T) :
    (RingHom.ker (g.comp f)).map f = RingHom.ker g :=
  Ideal.map_comap_of_surjective f hf (RingHom.ker g)

theorem first_order_ideal [IsLocalRing A] [IsNoetherianRing A]
    (f : A →+* C) (hf : Surjective f) (J I : Ideal A)
    (hi : I ≠ ⊤) (ker : RingHom.ker f = I ^ 2) (eq : J.map f = I.map f) : J = I := by
  have h := congrArg (Ideal.comap f) eq
  rw [Ideal.comap_map_of_surjective f hf, Ideal.comap_map_of_surjective f hf] at h
  change J ⊔ RingHom.ker f = I ⊔ RingHom.ker f at h
  rw [ker, sup_eq_left.mpr (show I^2 ≤ I from Ideal.pow_le_self (by decide))] at h
  refine le_antisymm (le_sup_left.trans h.le) ?_
  have ja : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal hi
  rw [Ideal.jacobson_bot] at ja
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian I) ja
  rw [pow_two] at h
  exact h.ge

end ANNS.ChapterIV.SteinLimit
