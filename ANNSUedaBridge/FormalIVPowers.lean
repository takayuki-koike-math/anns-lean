module

public import ANNSUedaBridge.FormalIVOrder
public import ANNSUedaBridge.FormalIVCoefficients
public import ANNSUedaBridge.FormalIVGenerators

/-! # ANNS IV.2.14. The projection kernels are powers of the first kernel -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

namespace Layers
variable {A : ℕ → Type*} [∀ n, CommRing (A n)] (D : Layers A)

/-- The ideal of positive order in the ring of all compatible sections. -/
abbrev ideal : Ideal D.B := RingHom.ker (D.ev 0)

theorem finite_approximants (fg : (D.b 1).FG) :
    ∃ H : Ideal D.B, H.FG ∧ H ≤ D.ideal ∧ ∀ n, H.map (D.ev n) = D.b n := by
  obtain ⟨H,hH,hsub,hl⟩ := finite_lift (D.ev_surjective 1) (D.F 1)
    (by rw [D.image_one]; exact fg)
  refine ⟨H,hH,hsub,?_⟩
  intro n
  refine le_antisymm ((Ideal.map_mono (f := D.ev n) hsub).trans (D.image_one n).le)
    (nil_generate ?_ (D.nil n))
  change D.F 1 ≤ H ⊔ D.F 2 at hl
  have h := Ideal.map_mono (f := D.ev n) hl
  rwa [D.image_one,Ideal.map_sup,D.image] at h

theorem pow_sub (H : Ideal D.B) (sub : H ≤ D.ideal) (p : ℕ) : H ^ p ≤ D.F p := by
  cases p with
  | zero => exact le_top
  | succ k =>
    rw [F,← Ideal.map_eq_bot_iff_le_ker,Ideal.map_pow]
    have h : H.map (D.ev k) ≤ D.b k :=
      (Ideal.map_mono sub).trans (D.image_one k).le
    exact eq_bot_iff.mpr ((Ideal.pow_right_mono h (k+1)).trans (D.nil k).le)

/-- A finite set lifting the generators modulo the square simultaneously
generates every projection kernel by the corresponding products. -/
theorem powers_from_lifts {H : Ideal D.B} (fg : H.FG) (sub : H ≤ D.ideal)
    (images : ∀ n, H.map (D.ev n) = D.b n) (p : ℕ) : D.F p = H ^ p := by
  have h := D.pow_sub H sub p
  refine le_antisymm (D.order.generate (Ideal.FG.pow fg) h p ?_) h
  intro n
  change D.F p ⊓ D.F n ≤ D.F (n-p) * H ^ p ⊔ D.F (n+1)
  by_cases hn : p ≤ n
  · refine inf_le_right.trans (lift_inclusion (D.ev_surjective n) ?_)
    rw [D.image,Ideal.map_mul,D.image,Ideal.map_pow,images,← pow_add,
      Nat.sub_add_cancel hn]
  · exact (inf_le_left.trans (D.reversed (show n+1 ≤ p by omega))).trans le_sup_right

theorem adic (fg : (D.b 1).FG) : D.ideal.FG ∧ ∀ p, D.F p = D.ideal ^ p := by
  obtain ⟨H,hH,sub,image⟩ := D.finite_approximants fg
  have he := D.powers_from_lifts hH sub image
  have hi : D.ideal = H := (he 1).trans (pow_one H)
  rw [hi]
  exact ⟨hH,he⟩

end Layers

end ANNS.ChapterIV.SteinLimit
