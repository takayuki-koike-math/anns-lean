module

public import Mathlib.RingTheory.Noetherian.OfPrime
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Finiteness.Ideal

/-! A ring with a Noetherian quotient by a finitely generated nil ideal is Noetherian, using the prime ideal criterion. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
include hf


theorem lift_generators {s : Set B} {t : Set A} (h : f '' t = s) :
    Ideal.comap f (Ideal.span s) = Ideal.span t ⊔ RingHom.ker f := by
  rw [← h,← Ideal.map_span,Ideal.comap_map_of_surjective _ hf]
  rfl

theorem comap_fg (hk : (RingHom.ker f).FG) {J : Ideal B} (hj : J.FG) :
    (Ideal.comap f J).FG := by
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp hj
  have e' := hf
  choose d hd using e'
  have e : f '' (d '' s) = s := by rw [Set.image_image]; simp only [hd,Set.image_id']
  change Ideal.span s = J at he
  rw [← he,lift_generators f hf e]
  exact (Submodule.fg_span (hs.image d)).sup hk

theorem of_nil_kernel [IsNoetherianRing B] (hk : (RingHom.ker f).FG)
    (hn : ∀ x ∈ RingHom.ker f, IsNilpotent x) : IsNoetherianRing A := by
  apply IsNoetherianRing.of_prime
  intro I hi
  have h : RingHom.ker f ≤ I := by
    intro x hx
    obtain ⟨n,e⟩ := hn x hx
    exact hi.mem_of_pow_mem n (e.symm ▸ I.zero_mem)
  have e := comap_fg f hf hk (IsNoetherian.noetherian (Ideal.map f I))
  change Ideal.comap f ⊥ ≤ I at h
  rw [Ideal.comap_map_of_surjective _ hf,sup_eq_left.mpr h] at e
  exact e
end Oka.Grauert.StalkRing
