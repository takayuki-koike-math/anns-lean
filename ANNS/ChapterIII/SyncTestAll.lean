module

public import ANNS.ChapterIII.SyncTestPrecision

/-! # ANNS III.2.71–72. A fixed window controls the full rank ideal, in all degrees -/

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

namespace TestBound

variable (b : TestBound α I (profile α I) k C₀ D)
    (e : Fintype.card (Cut ι k) ≤ C₀) (q : PivotData w I o k Z)
include b e q in
theorem det [Fintype σ] [DecidableEq σ] (hp : ∀ i, (p i).card ≤ d)
    (hz : ∀ j, z j ∈ I) (h : profile α I d < Fintype.card σ) :
    (w.table p z).det ∈ D := by
  obtain ⟨X,b₀⟩ := b.cover e q d
  rw [w.profile_eq o I] at h
  apply closed_ideal
  intro n
  let f := Ideal.Quotient.mk (precision D n)
  choose c u using fun j => column_mod X (w.series (z j)) (b₀ (w.series_mem (hz j))) n
  change (w.table p z).det ∈ precision D n
  rw [← Ideal.Quotient.eq_zero_iff_mem,RingHom.map_det]
  have v : f.mapMatrix (w.table p z) =
      Matrix.of fun i j => ∑ l, f (c j l) * f (X l (p i)) :=
    Matrix.ext fun i j => u j _ (hp i)
  exact (congrArg Matrix.det v).trans
    (short_det (fun i l => f (X l (p i))) (fun j l => f (c j l)) h)

include b e in
/-- There is no compact target in this assertion. The same cutoff is valid
at every point with the given full profile. -/
theorem all_ranks (w : Axes α ι) (ord : MonomialOrder ι) (v : Window ι (profile α I) k)
    (d m r : ℕ) (l : profile α I d < m) :
    minorIdeal α I d m r ≤ D := by
  obtain ⟨Z,q⟩ := w.pivot_data ord v
  rw [w.intrinsic]
  apply Axes.minors_le.mpr
  intro p z h
  exact b.det e q (fun i => (p.val i).property) h (by rwa [Fintype.card_fin])

end TestBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
