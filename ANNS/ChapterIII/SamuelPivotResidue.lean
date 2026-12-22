module

public import ANNS.ChapterIII.SamuelPivotOriginal

/-! # ANNS III.2.71–72. Agreement with normalized columns modulo the coefficient ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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
variable {o : MonomialOrder ι} {M : Submodule A (Multiset ι → A)}

namespace Square

variable (a₀ : Square w I H k p z)
    (e : ∀ i j, w.entry (p i) (z j) = if i = j then 1 else 0)
include a₀ e

theorem original_diff (j : σ) :
    w.series (z j) - w.normalized p z j ∈ maximalIdeal A • w.source I := by
  have t : w.normalized p z j = ∑ i : σ, (if i = j then (1:A) else 0) • w.normalized p z i :=
    by simp [ite_smul]
  rw [a₀.original j,t,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [← sub_smul]
  refine Submodule.smul_mem_smul ?_ (a₀.normalized_source i)
  rw [← value_zero w.coeff,map_sub,sub_eq_zero]
  simp only [apply_ite (value w.coeff),map_one,map_zero]
  exact e i j

theorem push_diff (j : σ) (t : Multiset ι) :
    push t (w.series (z j)) - push t (w.normalized p z j) ∈
    maximalIdeal A • w.source I := by
  rw [← map_sub]
  exact push_scale (a₀.original_diff e j) t fun _ h => w.push_mem h t

theorem same_residue (j : σ) (s : Multiset ι) :
    w.op s (z j) - w.normalized p z j s ∈ maximalIdeal A := by
  have m := a₀.original_diff e j
  suffices t : ∀ g ∈ maximalIdeal A • w.source I, g s ∈ maximalIdeal A from t _ m
  intro g h
  exact Submodule.smul_induction_on (p := fun y => y s ∈ maximalIdeal A) h
    (fun b hb y _ => Ideal.mul_mem_right (y s) _ hb)
    (fun _ _ v u => Ideal.add_mem _ v u)

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
