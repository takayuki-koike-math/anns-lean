module

public import ANNS.ChapterIII.SamuelBoxColumns

/-! # ANNS III.2.71–72. The rank bound and control of every unselected coefficient at equality -/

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

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι]
variable (W : Axes β ι)
variable {N : Set (Multiset ι)}

theorem Transport.select_zero (N : Set (Multiset ι)) (k : ℕ) (g : w.space J) :
    Transport.select W N k g = 0 ↔
      ∀ s : Positions N k, g.val s.val.val ∈ maximalIdeal B ^ (k-s.val.val.card+1) := by
  rw [funext_iff]
  exact forall_congr' fun _ => W.row_zero _

include W in
theorem Columns.compare (a : Columns w J N k) :
    weightedCount ι (counts N) k ≤ weightedCount ι (profile β J) k ∧
    (weightedCount ι (profile β J) k ≤ weightedCount ι (counts N) k →
      ∀ g ∈ w.space J, (∀ s : Positions N k, g s.val.val ∈ maximalIdeal B ^ (k-s.val.val.card+1)) →
        Weight (maximalIdeal B) (k+1) g) := by
  let _ := β.toAlgebra
  let p : w.space J →ₗ[ℂ] Samples W J k :=
    { toFun := Transport.observe W k
      map_add' := Transport.observe_add W k
      map_smul' := Transport.observe_const W k }
  let q : w.space J →ₗ[ℂ] Box N k :=
    { toFun := Transport.select W N k
      map_add' := fun x y => funext fun s => W.row_add _ (x.val s.val.val) (y.val s.val.val)
      map_smul' := fun z x => funext fun s => W.row_scale _ z (x.val s.val.val) }
  have e (x : w.space J) (r : p x = 0) : q x = 0 := by
    have u := (Transport.observe_zero W k x).mp r
    apply (Transport.select_zero W N k x).mpr
    intro s
    rw [show k-s.val.val.card+1 = k+1-s.val.val.card by have := s.val.property; omega]
    exact u _
  have t := compare_observations p q (Transport.select_surjective W a) e
  rw [sample_dimension,box_dimension] at t
  refine ⟨t.1,fun r g hg u => (Transport.observe_zero W k ⟨g,hg⟩).mp ?_⟩
  exact t.2 r _ ((Transport.select_zero W N k ⟨g,hg⟩).mpr u)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
