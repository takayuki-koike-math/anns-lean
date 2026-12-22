module

public import ANNS.ChapterIII.SamuelDiagramNormal

/-! # ANNS III.2.71–72. Finite vertices by Dickson's lemma -/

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

def vertices (D : Set (Multiset ι)) := {s | Minimal (· ∈ D) s}

theorem dickson (D : Set (Multiset ι)) : D.IsPWO := by
  intro f
  obtain ⟨i,j,h,r⟩ := wellQuasiOrdered_le (fun n k => Multiset.count k (f n).val)
  exact ⟨i,j,h,Multiset.le_iff_count.mpr r⟩

theorem finite_vertices (D : Set (Multiset ι)) : (vertices D).Finite := by
  have h : IsAntichain (· ≤ ·) (vertices D) := by
    intro s hs t ht e l
    exact e (le_antisymm l (ht.2 hs.1 l))
  exact h.finite_of_partiallyWellOrderedOn (dickson _)

theorem has_vertex (h : s ∈ D) : ∃ t ∈ vertices D, t ≤ s := by
  obtain ⟨t,e,u⟩ := (dickson D).exists_le_minimal h
  exact ⟨t,u,e⟩

theorem vertex_bound (D : Set (Multiset ι)) : ∃ b, ∀ s ∈ vertices D, s.card ≤ b :=
  by
    obtain ⟨b,h⟩ := ((finite_vertices D).image Multiset.card).bddAbove
    exact ⟨b,fun s hs => h (mem_image_of_mem _ hs)⟩

theorem generated (u : IsUpperSet G) (e : vertices D ⊆ G) : D ⊆ G := by
  intro s hs
  obtain ⟨t,ht,r⟩ := has_vertex hs
  exact u r (e ht)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
