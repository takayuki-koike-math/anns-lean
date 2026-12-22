module

public import ANNS.ChapterIII.SamuelPairsAll

/-! # ANNS III.2.71–72. Evaluation of shifted spans and of their coefficient-ideal multiples -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}

theorem eval_span (e : ∀ i t, C i t → push t (G i) s ∈ J)
    (a : g ∈ shiftSpan G C) : g s ∈ J := by
  refine Submodule.span_induction (p := fun y _ => y s ∈ J) ?_
    (Ideal.zero_mem _) (fun _ _ _ _ h t => Ideal.add_mem _ h t)
    (fun b _ _ h => Ideal.mul_mem_left _ b h) a
  rintro _ ⟨i,t,h,rfl⟩
  exact e i t h

theorem eval_power (e : ∀ y ∈ M, y s ∈ J^n) (a : g ∈ J^d • M) :
    g s ∈ J^(d+n) := by
  rw [pow_add]
  exact Submodule.smul_induction_on (p := fun y => y s ∈ J^d * J^n) a
    (fun _ hb _ hy => Ideal.mul_mem_mul hb (e _ hy))
    (fun _ _ u v => Ideal.add_mem _ u v)

theorem eval_smul (a : g ∈ J • M) (s : Multiset ι) : g s ∈ J :=
  Submodule.smul_induction_on (p := fun y => y s ∈ J) a
    (fun _ hb y _ => Ideal.mul_mem_right (y s) _ hb)
    (fun _ _ u v => Ideal.add_mem _ u v)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
