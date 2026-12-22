module

public import ANNS.ChapterIII.MarkedPowerTest

/-! # ANNS III.2.71–72. The chain rule from parameters using separation by powers of the maximal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable [IsLocalRing A] [IsLocalRing B]
variable {D₁ D₂ : A → B} {u : ι → A}

theorem compare_maps (h : AlongMap α f D₁) (g : AlongMap α f D₂) (c : Coeff α)
    (gen : maximalIdeal A = Ideal.span (range u)) (hf : ∀ i, f (u i) ∈ maximalIdeal B)
    (e : ∀ i, D₁ (u i) = D₂ (u i)) (n : ℕ) (a : A) :
    D₁ a - D₂ a ∈ maximalIdeal B ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := c a
    have aux (b : A) (hb : b ∈ maximalIdeal A) :
        D₁ b - D₂ b ∈ maximalIdeal B ^ (n+1) := by
      rw [gen] at hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨i,rfl⟩ := hb
        rw [e i,sub_self]
        exact Ideal.zero_mem _
      | zero =>
        have q : D₁ 0 = 0 := by simpa using h.const 0
        have r : D₂ 0 = 0 := by simpa using g.const 0
        rw [q,r,sub_self]
        exact Ideal.zero_mem _
      | add b d _ _ hb hd =>
        rw [h.add,g.add,add_sub_add_comm]
        exact Ideal.add_mem _ hb hd
      | smul r b hb h' =>
        have hm : f b ∈ maximalIdeal B := by
          suffices Ideal.span (range u) ≤ Ideal.comap f (maximalIdeal B) from this hb
          apply Ideal.span_le.mpr
          rintro _ ⟨i,rfl⟩
          exact hf i
        change D₁ (r*b) - D₂ (r*b) ∈ _
        rw [h.mul,g.mul,add_sub_add_comm,← mul_sub,← mul_sub]
        apply Ideal.add_mem _ (Ideal.mul_mem_left _ _ h')
        rw [pow_succ']
        exact Ideal.mul_mem_mul hm (ih r)
    have t := aux _ hz
    have hr : D₁ a - D₂ a = D₁ (a - α z) - D₂ (a - α z) := by
      have H := h.add (a - α z) (α z)
      have G := g.add (a - α z) (α z)
      rw [sub_add_cancel,h.const,add_zero] at H
      rw [sub_add_cancel,g.const,add_zero] at G
      rw [← H,← G]
    exact hr.symm ▸ t

theorem maps_unique [IsNoetherianRing B] (h : AlongMap α f D₁) (g : AlongMap α f D₂)
    (c : Coeff α) (gen : maximalIdeal A = Ideal.span (range u))
    (hf : ∀ i, f (u i) ∈ maximalIdeal B) (e : ∀ i, D₁ (u i) = D₂ (u i)) : D₁ = D₂ := by
  funext x
  have he : D₁ x - D₂ x ∈ ⨅ n : ℕ, maximalIdeal B ^ n :=
    Ideal.mem_iInf.mpr (fun n => compare_maps h g c gen hf e n x)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top,
    Ideal.mem_bot,sub_eq_zero] at he
  exact he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
