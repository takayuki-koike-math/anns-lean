module

public import ANNS.ChapterIII.SamuelBoxCompare

/-! # ANNS III.2.71–72. Projection onto all pivot jets is surjective -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}
variable {N : Set (Multiset ι)}

/-- A simultaneous choice of normalized columns on a finite diagram. -/
def Columns (w : Transport β ι) (J : Ideal B) (N : Set (Multiset ι)) (k : ℕ) : Prop :=
  ∀ i : Positions N k, ∃ g ∈ w.space J, ∀ j : Positions N k,
    g j.val.val = if j = i then 1 else 0

theorem Columns.truncate (h : Columns w J N k) (e : d ≤ k) : Columns w J N d := by
  let t : Positions N d → Positions N k := fun i =>
    ⟨⟨i.val.val,i.val.property.trans e⟩,i.property⟩
  have q : Function.Injective t := by
    intro i j r
    exact Subtype.ext (Subtype.ext (congrArg (fun s : Positions N k => s.val.val) r))
  intro i
  obtain ⟨g,a,l⟩ := h (t i)
  refine ⟨g,a,fun j => ?_⟩
  exact (l (t j)).trans (by simp only [q.eq_iff])

theorem Columns.lift [Fintype ι] (h : Columns w J N k) (b : Positions N k → B) :
    ∃ g ∈ w.space J, ∀ j : Positions N k, g j.val.val = b j := by
  choose G a e using h
  refine ⟨∑ i, b i • G i,Submodule.sum_mem _ (fun i _ =>
    (w.space J).smul_mem (b i) (a i)),?_⟩
  intro j
  simp [Finset.sum_apply,e]

namespace Transport

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι]
variable (W : Axes β ι)

def select (W : Axes β ι) (N : Set (Multiset ι)) (k : ℕ) (g : w.space J) : Box N k :=
  fun s => W.row _ (g.val s.val.val)

theorem select_surjective (h : Columns w J N k) :
    Function.Surjective (select W N k (w := w) (J := J)) := by
  intro b
  have a (i : Positions N k) : ∃ z : B, W.row _ z = b i := by
    have t : b i ∈ W.rows ⊤ (k-i.val.val.card) := by rw [W.rows_top]; trivial
    obtain ⟨z,_,e⟩ := W.mem_rows.mp t
    exact ⟨z,e⟩
  choose z e using a
  obtain ⟨g,q,t⟩ := h.lift z
  refine ⟨⟨g,q⟩,?_⟩
  funext i
  exact (congrArg (W.row _) (t i)).trans (e i)

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
