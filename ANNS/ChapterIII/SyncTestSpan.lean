module

public import ANNS.ChapterIII.SyncTestBound

/-! # ANNS III.2.71–72. One shifted Taylor column per position of the diagram -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open Samuel Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D I : Ideal A}
    {a x y : A} {ι σ τ : Type} {m n k d r C₀ : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {H : ℕ → ℕ}
variable {p : σ → Multiset ι} {z : σ → A}
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {o : MonomialOrder ι}
variable {Z : Positions (w.diagram o I) k → A}

def jetKernel (D : Ideal A) (d : ℕ) : Submodule A (Multiset ι → A) where
  carrier := {x | ∀ s, s.card ≤ d → x s ∈ D}
  zero_mem' := fun _ _ => Ideal.zero_mem _
  add_mem' a b := fun s l => D.add_mem (a s l) (b s l)
  smul_mem' c _ a := fun s l => Ideal.mul_mem_left _ c (a s l)

/-- Modulo D, at most H(d) columns are needed to every precision.
No upper bound on d occurs in the hypotheses. -/
theorem TestBound.cover (b : TestBound α I (profile α I) k C₀ D)
    (e : Fintype.card (Cut ι k) ≤ C₀) (q : PivotData w I o k Z) (d : ℕ) :
    ∃ X : Positions (w.diagram o I) d → Multiset ι → A,
      w.source I ≤ approx (maximalIdeal A) (Submodule.span A (range X) ⊔ jetKernel D d) := by
  choose j t eq using fun s : Positions (w.diagram o I) d =>
    q.small.pick s.property
  let X := fun s : Positions (w.diagram o I) d =>
    push (t s) (w.normalized slot Z (j s))
  refine ⟨X,?_⟩
  apply w.source_approx_shifts o
  intro s hs
  have u : ∃ (i : Positions (w.diagram o I) k) (v : Multiset ι),
      s = slot i + v ∧ push v (w.normalized slot Z i) ∈
        Submodule.span A (range X) ⊔ jetKernel D d := by
    by_cases l : s.card ≤ d
    · let p : Positions (w.diagram o I) d := ⟨⟨s,l⟩,hs⟩
      exact ⟨j p,t p,(eq p).1,Submodule.mem_sup_left
        (Submodule.subset_span (mem_range_self p))⟩
    obtain ⟨i,v,h,_⟩ := q.small.pick hs
    refine ⟨i,v,h,Submodule.mem_sup_right ?_⟩
    intro r hr
    exact b.below_shift e q.square i (by rw [← h]; omega)
  obtain ⟨i,v,h,g⟩ := u
  refine ⟨_,v,_,q.square.inside i,q.leading i,h,?_⟩
  exact (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left g)).mp
    (Submodule.mem_sup_right (q.square.push_diff q.entries i v))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
