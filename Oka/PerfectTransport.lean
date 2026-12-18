module

public import Oka.PerfectTranslation

/-! The comparison can be carried across a change of stalk model, preserving the exact matrices under the identification of local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {S : Type} [CommRing S] {C : Cochains R} {E : Cochains S} {j : ℕ}
variable {φ : R ≃+* S}

namespace Translation
variable (u : Translation φ C E)
variable {P : Ideal R} {Q : Ideal S} (w : Q.comap φ.toRingHom = P)
variable {F : Block C j I J} {G : Block C (j+1) J K}
include w

theorem step (s : Step P F G) : Step Q (u.translate F) (u.translate G) := by
  constructor
  · intro a ha
    obtain ⟨v,rfl⟩ := send_onto φ.toRingHom φ.surjective a
    rw [send_ideal,w] at ha
    rw [u.lift,s.kills v ha,map_zero]
  · intro a
    obtain ⟨v,rfl⟩ := send_onto φ.toRingHom φ.surjective a
    rw [u.out,u.lift,u.lift,← u.comm,s.chain]
  · intro a
    obtain ⟨v,rfl⟩ := send_onto φ.toRingHom φ.surjective a
    rw [u.out,u.out,s.square,send_zero]
  · intro x a h ha
    obtain ⟨v,rfl⟩ := send_onto φ.toRingHom φ.surjective a
    obtain ⟨y,rfl⟩ := (u.atTerm j).surjective x
    rw [u.out,send_ideal,w] at ha
    rw [u.lift,← u.comm] at h
    obtain ⟨c,b,hc,hb⟩ := s.solve y v ((u.atTerm _).injective h) ha
    exact ⟨sendRow φ.toRingHom c,u.atTerm (j-1) b,by rw [u.lift,hc,map_add,u.left],
      by rw [u.out,← send_sub,send_ideal,w]; exact hb⟩

theorem ready (h : Ready P C j F) : Ready Q E j (u.translate F) := by
  induction h with
  | top i h =>
    rw [u.blank]
    refine .top _ fun j hj => ?_
    have := h j hj
    exact (u.atTerm j).surjective.subsingleton
  | cons s _ ih => exact .cons (u.step w s) ih

include u in
theorem presents {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
    (h : Presents C j P A B) : Presents E j Q (transport φ A) (transport φ B) := by
  obtain ⟨F,G,rfl,rfl,s,r⟩ := h
  exact ⟨u.translate F,u.translate G,rfl,rfl,u.step w s,u.ready w r⟩

end Translation
end Oka.Grauert.Perfect
