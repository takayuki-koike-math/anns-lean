module

public import ANNS.ChapterIII.SamuelCompactRank

/-! # ANNS III.2.71–72. Finiteness and a uniform cutoff for a fixed profile -/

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

theorem Stabilizes.prefix {f : ℕ → ℕ} (e : Stabilizes (N ∘ f) D) (hf : StrictMono f)
    (h : ∀ j k, k ≤ j → counts (N j) k = H k) : counts D = H := by
  funext k
  obtain ⟨j,b,g⟩ := ((e.rank k).and (eventually_ge_atTop k)).exists
  exact b.symm.trans (h _ _ (g.trans (hf.id_le j)))

def family (ι : Type) [Fintype ι] (H : ℕ → ℕ) :=
  {D : Set (Multiset ι) | IsUpperSet D ∧ counts D = H}

theorem finite_family (ι : Type) [Fintype ι] (H : ℕ → ℕ) :
    (family ι H).Finite := by
  by_contra h
  let v := Set.Infinite.natEmbedding _ h
  let N (j : ℕ) := (v j).val
  have a (j : ℕ) : N j ∈ family ι H := (v j).property
  obtain ⟨D,f,hf,e⟩ := diagonal_subsequence N
  have q := e.prefix (H := H) hf (fun j k _ => congrFun (a j).2 k)
  have t : ∀ᶠ j in atTop, D = N (f j) :=
    (e.contains (fun j => (a _).1)).mono fun j b => counts_ext b (q.trans (a (f j)).2.symm)
  obtain ⟨j,u⟩ := t.exists
  obtain ⟨i,r,l⟩ := (t.and (eventually_gt_atTop j)).exists
  exact l.ne (hf.injective (v.injective (Subtype.ext (u.symm.trans r))))

theorem cutoff (ι : Type) [Fintype ι] (H : ℕ → ℕ) :
    ∃ b : ℕ, ∀ D : Set (Multiset ι), IsUpperSet D →
      (∀ k, k ≤ b → counts D k = H k) → ∃ G ∈ family ι H, G ⊆ D := by
  by_contra! r
  choose N u t l using r
  obtain ⟨D,f,hf,e⟩ := diagonal_subsequence N
  have a : D ∈ family ι H := ⟨e.upper (fun _ => u _),e.prefix hf t⟩
  obtain ⟨j,m⟩ := (e.contains (fun _ => u _)).exists
  exact l (f j) D a m

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
