module

public import ANNS.ChapterIII.SamuelChangeOperators

/-! # ANNS III.2.71–72. Uniform expansions of mixed derivatives in other coordinates -/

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
variable {κ : Type} [Fintype κ] {w₁ : Axes α κ}

namespace Axes

theorem differentiate_span (d₀ : FieldDer α) {v : A → A} (hv : v ∈ w.operators n) :
    (fun a => d₀ (v a)) ∈ w.operators (n+1) := by
  induction hv using Submodule.span_induction with
  | mem b h =>
    obtain ⟨s,rfl⟩ := h
    exact w.differentiate_op d₀ s.property
  | zero =>
    rw [show (fun a => d₀ ((0 : A → A) a)) = 0 from funext fun _ => d₀.zero]
    exact (w.operators (n+1)).zero_mem
  | add x y _ _ ih ik =>
    have r : (fun a => d₀ ((x+y) a)) =
        (fun a => d₀ (x a)) + (fun a => d₀ (y a)) := by
      funext a
      exact FieldDer.add _ _ _
    rw [r]
    exact (w.operators (n+1)).add_mem ih ik
  | smul c x h ih =>
    have r : (fun a => d₀ ((c • x) a)) =
        c • (fun a => d₀ (x a)) + d₀ c • x := by
      funext a
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,FieldDer.mul]
      ring
    rw [r]
    exact (w.operators (n+1)).add_mem ((w.operators (n+1)).smul_mem _ ih)
      ((w.operators (n+1)).smul_mem _ (w.operators_mono (Nat.le_succ n) h))

theorem change_mem (w : Axes α ι) (w₁ : Axes α κ) (s : Multiset κ) :
    w₁.op s ∈ w.operators s.card := by
  induction s using Multiset.induction_on with
  | empty => exact w.operator (s := 0) le_rfl
  | cons i s ih =>
    rw [Multiset.card_cons]
    rw [show w₁.op (i ::ₘ s) = (fun a => w₁.dir i (w₁.op s a)) from
      funext (w₁.step i s)]
    exact w.differentiate_span (w₁.dir i) ih

theorem change (w : Axes α ι) (w₁ : Axes α κ) (s : Multiset κ) :
    ∃ c : Cut ι s.card → A, ∀ a, w₁.op s a = ∑ j, c j * w.op j.val a := by
  obtain ⟨c,t⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (w.change_mem w₁ s)
  refine ⟨c,fun a => ?_⟩
  have e := congrFun t.symm a
  rw [Finset.sum_apply] at e
  exact e

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
