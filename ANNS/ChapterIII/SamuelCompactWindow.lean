module

public import ANNS.ChapterIII.SamuelCompactFamily

/-! # ANNS III.2.71–72. Finite determination of one-sided rank comparisons -/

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
variable {H : ℕ → ℕ}

/-- A single stopping index for comparisons and a uniform bound
on the generator degrees of all diagrams with profile H. -/
structure Window (ι : Type) [Fintype ι] (H : ℕ → ℕ) (k : ℕ) : Prop where
  positive : 1 ≤ k
  compare : ∀ D : Set (Multiset ι), IsUpperSet D →
    (∀ r, r ≤ k → counts D r = H r) → H ≤ counts D
  small : ∀ D ∈ family ι H, ∀ s ∈ vertices D, 2 * s.card ≤ k

theorem window (ι : Type) [Fintype ι] (H : ℕ → ℕ) : ∃ k, Window ι H k := by
  obtain ⟨b,e⟩ := cutoff ι H
  have t := (finite_family ι H).biUnion (fun D _ => finite_vertices D)
  obtain ⟨d,h⟩ := (t.image Multiset.card).bddAbove
  refine ⟨b + 2*d + 1,?_,?_,?_⟩
  · omega
  · intro D a u
    obtain ⟨G,l,v⟩ := e D a (fun i hi => u i (by omega))
    exact l.2 ▸ counts_mono v
  intro D a s hs
  have r : s.card ≤ d := h (mem_image_of_mem _ (mem_biUnion a hs))
  omega

theorem Axes.compare [IsLocalRing A] [IsNoetherianRing A] (w : Axes α ι)
    (o : MonomialOrder ι) (v : Window ι H k) (I : Ideal A)
    (p : ∀ r, r ≤ k → profile α I r = H r) : H ≤ profile α I := by
  rw [w.profile_eq o] at p ⊢
  exact v.compare _ (w.upper o I) p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
