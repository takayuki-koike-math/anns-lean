module

public import ANNS.ChapterIII.SamuelGenerateProduct

/-! # ANNS III.2.71–72. Finitely many product columns generate the jet module -/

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
variable {τ : Type} {z₀ : Cut ι k → A}

def products (z₀ : Cut ι k → A) (z : σ → A) (i : σ × Cut ι k) := z₀ i.2 * z i.1

omit [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] in
theorem products_mem (h : I = Ideal.span (range z)) (z₀ : Cut ι k → A) (i : σ × Cut ι k) :
    products z₀ z i ∈ I := by
  rw [h]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_range_self i.1))

namespace Axes

theorem generate [Fintype σ] (h : IsUnit (w.table Subtype.val z₀).det)
    (hv : I = Ideal.span (range z)) (ha : a ∈ I) :
    ∃ c : σ × Cut ι k → A, w.column k a =
      ∑ j, c j • w.column k (products z₀ z j) := by
  rw [hv] at ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  choose d e using fun i => w.multiply h (b i) (z i)
  refine ⟨fun j => d j.1 j.2,?_⟩
  rw [w.column_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => e i

theorem generate_entries [Fintype σ] (h : IsUnit (w.table Subtype.val z₀).det)
    (hv : I = Ideal.span (range z)) (ha : a ∈ I) :
    ∃ c : σ × Cut ι k → A, ∀ s : Multiset ι, s.card ≤ k →
      w.op s a = ∑ j, c j * w.op s (products z₀ z j) := by
  obtain ⟨c,hc⟩ := w.generate h hv ha
  refine ⟨c,fun t ht => ?_⟩
  have u := congrFun hc ⟨t,ht⟩
  rw [Finset.sum_apply] at u
  exact u

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
