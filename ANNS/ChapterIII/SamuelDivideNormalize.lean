module

public import ANNS.ChapterIII.SamuelDivideBasic

/-! # ANNS III.2.71–72. Normalized quotients satisfy the transport conditions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}

variable [Fintype σ] [DecidableEq σ]

variable {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
    {w₀ : Transport β ι}

namespace Square

variable (a₀ : Square w I H k p z) (a₁ : Passage α β f I J ε)

theorem normalized_linear (j : σ)
    (d₀ : Divided f ε (p j).card (w.normalized p z j) g) :
    ε^(p j).card • g =
      ∑ i, f ((w.table p z)⁻¹ i j) • scaled w f ε (z i) := by
  funext s
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,d₀,Axes.normalized_sum,
    map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,scaled,map_mul]
  ring

include a₀ a₁

theorem divided_slot (j : σ) (d₀ : Divided f ε (p j).card (w.normalized p z j) g)
    (i : σ) : g (p i) = if i = j then 1 else 0 := by
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem a₁.lift.regular (p j).card)).mp
  rw [d₀,w.normalized_slot a₀.unit]
  by_cases h : i = j <;> simp [h]

theorem divided_mem (t₁ : Lifts w f ε w₀) (j : σ)
    (d₀ : Divided f ε (p j).card (w.normalized p z j) g) :
    g ∈ w₀.space J := by
  apply Transport.cancel (a₁.cancel.pow (p j).card)
  rw [normalized_linear j d₀]
  exact Submodule.sum_mem _ fun i _ =>
    (w₀.space J).smul_mem _ (t₁.scaled_mem (a₁.maps (a₀.inside i)))

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
