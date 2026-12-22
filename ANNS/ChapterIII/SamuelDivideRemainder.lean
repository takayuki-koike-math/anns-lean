module

public import ANNS.ChapterIII.SamuelDivideNormalize

/-! # ANNS III.2.71–72. Divided residual columns and reassembly of the scaled jet -/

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

variable {G : σ → Multiset ι → B}
variable (a₀ : Square w I H k p z) (a₁ : Passage α β f I J ε)
    (d₁ : ∀ j, Divided f ε (p j).card (w.normalized p z j) (G j))
    (d₂ : Divided f ε (k+1) (w.residueColumn p z a) g)

include d₁ d₂

theorem rest_linear :
    ε^(k+1) • g = scaled w f ε a -
      ∑ j, f (w.op (p j) a) • (ε^(p j).card • G j) := by
  funext s
  rw [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,d₂,Axes.residueColumn,
    map_sub,map_sum,mul_sub,Finset.mul_sum,scaled]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,d₁ j,map_mul]
  ring

theorem decompose :
    scaled w f ε a = ε^(k+1) • g +
      ∑ j, (ε^(p j).card * f (w.op (p j) a)) • G j := by
  rw [rest_linear d₁ d₂,sub_add_eq_add_sub]
  simp only [mul_smul,smul_comm (ε ^ _) (f _),add_sub_cancel_right]

include a₀ a₁

omit d₁ in
theorem rest_slot (i : σ) : g (p i) = 0 :=
  d₂.zero a₁.lift.regular (w.residue_slot a₀.unit a i)

theorem rest_mem (t₁ : Lifts w f ε w₀) (ha : a ∈ I) : g ∈ w₀.space J := by
  apply Transport.cancel (a₁.cancel.pow (k+1))
  rw [rest_linear d₁ d₂]
  apply (w₀.space J).sub_mem (t₁.scaled_mem (a₁.maps ha))
  exact Submodule.sum_mem _ fun j _ => (w₀.space J).smul_mem _
    ((w₀.space J).smul_mem _ (a₀.divided_mem a₁ t₁ j (d₁ j)))

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
