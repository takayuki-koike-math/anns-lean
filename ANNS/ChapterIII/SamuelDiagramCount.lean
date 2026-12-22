module

public import ANNS.ChapterIII.SamuelDiagramTriangular

/-! # ANNS III.2.71–72. Cumulative counts of the diagram equal the profile -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)
variable (o : MonomialOrder ι)

def counts (D : Set (Multiset ι)) (k : ℕ) : ℕ :=
  Fintype.card (Positions D k)

namespace Axes

theorem surjective (I : Ideal A) (k : ℕ) : Function.Surjective (w.project o I k) := by
  apply triangular (fun s => key o s.val.val) ?_
  · intro s
    obtain ⟨a,ha,l⟩ := s.property
    refine ⟨⟨w.row k a,⟨a,ha,rfl⟩⟩,fun h => l.1 ((w.entry_zero _ _).mp h),?_⟩
    intro t h
    exact (w.entry_zero _ _).mpr (l.2 _ h)
  intro s t h
  exact Subtype.ext (Subtype.ext (key_inj _ h))

theorem profile_eq (I : Ideal A) : profile α I = counts (w.diagram o I) := by
  funext k
  let e := LinearEquiv.ofBijective (w.project o I k) ⟨w.injective o I k,w.surjective o I k⟩
  rw [← w.rank,e.finrank_eq,Module.finrank_pi]
  rfl

theorem interpolate (I : Ideal A) (k : ℕ) (b : Positions (w.diagram o I) k → ℂ) :
    ∃ a ∈ I, ∀ t : Positions (w.diagram o I) k, w.entry t.val.val a = b t := by
  obtain ⟨⟨c,hc⟩,e⟩ := w.surjective o I k b
  obtain ⟨a,ha,rfl⟩ := w.mem_rows.mp hc
  exact ⟨a,ha,congrFun e⟩

theorem pivots (I : Ideal A) (k : ℕ) :
    ∃ a : Positions (w.diagram o I) k → A,
      (∀ s, a s ∈ I) ∧
        ∀ s t, w.entry t.val.val (a s) = if t = s then 1 else 0 := by
  choose a h e using fun s : Positions (w.diagram o I) k =>
    w.interpolate o I k (fun t => if t = s then 1 else 0)
  exact ⟨a,h,e⟩

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
