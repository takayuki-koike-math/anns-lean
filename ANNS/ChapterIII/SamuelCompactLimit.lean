module

public import ANNS.ChapterIII.SamuelCompactDickson

/-! # ANNS III.2.71–72. Eventual inclusion of the limiting diagram -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

open Filter Topology
variable [Fintype ι] {D G : Set (Multiset ι)} {N : ℕ → Set (Multiset ι)}

/-- Pointwise convergence on the discrete coefficient set. -/
def Stabilizes (N : ℕ → Set (Multiset ι)) (D : Set (Multiset ι)) :=
  ∀ s, ∀ᶠ j in atTop, s ∈ N j ↔ s ∈ D

theorem diagonal_subsequence (N : ℕ → Set (Multiset ι)) :
    ∃ (D : Set (Multiset ι)) (f : ℕ → ℕ), StrictMono f ∧ Stabilizes (N ∘ f) D := by
  let u (j : ℕ) (s : Multiset ι) : Bool := decide (s ∈ N j)
  obtain ⟨v,_,f,e,h⟩ := isCompact_univ.tendsto_subseq (x := u) (fun _ => mem_univ _)
  refine ⟨{s | v s = true},f,e,?_⟩
  intro s
  have l := (tendsto_pi_nhds.mp h s).eventually
    (show ∀ᶠ b in 𝓝 (v s), b = v s from 
      (isOpen_discrete {v s}).mem_nhds (mem_singleton _))
  filter_upwards [l] with j hj
  change (s ∈ N (f j) ↔ v s = true)
  change decide (s ∈ N (f j)) = v s at hj
  rw [← hj,decide_eq_true_eq]

namespace Stabilizes

omit [Fintype ι] in
theorem upper (e : Stabilizes N D) (h : ∀ j, IsUpperSet (N j)) : IsUpperSet D := by
  intro s t l a
  obtain ⟨j,g,f⟩ := ((e s).and (e t)).exists
  exact f.mp (h j l (g.mpr a))

theorem contains (e : Stabilizes N D) (h : ∀ j, IsUpperSet (N j)) :
    ∀ᶠ j in atTop, D ⊆ N j := by
  have aux : ∀ᶠ j in atTop, ∀ t ∈ vertices D, t ∈ N j :=
    (finite_vertices D).eventually_all.mpr fun t ht => (e t).mono fun _ u => u.mpr ht.1
  exact aux.mono fun j l => generated (h j) (fun _ a => l _ a)

end Stabilizes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
