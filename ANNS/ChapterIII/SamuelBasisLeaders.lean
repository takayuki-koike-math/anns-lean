module

public import ANNS.ChapterIII.SamuelBasisCancel

/-! # ANNS III.2.71–72. Generating the source to finite weight using leading indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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

variable {M : Submodule A (Multiset ι → A)} {o : MonomialOrder ι} {t₀ : Multiset ι → A}

namespace Axes

/-- One lift of each leading index suffices to generate all Taylor arrays
up to any specified finite error. -/
theorem source_le_of_heads (o : MonomialOrder ι)
    (e : errorSpace (maximalIdeal A) k ≤ M)
    (p : ∀ s ∈ w.diagram o I, ∃ y ∈ I, w.Leading o s y ∧ w.series y ∈ M) :
    w.source I ≤ M := by
  have step (a : A) (v : w.series a ∉ M) :
      ∃ s : Cut ι k, w.Leading o s.val a := by
    have q : a ∉ maximalIdeal A ^ (k+1) :=
      fun h => v (e ((w.series_weight h).mono (Nat.le_succ k)))
    obtain ⟨s,u⟩ := w.has_leader o q
    exact ⟨s,u⟩
  apply w.source_le
  intro a ha
  by_contra v
  let T := {s : Cut ι k | ∃ x ∈ I, w.Leading o s.val x ∧ w.series x ∉ M}
  have ne : T.Nonempty := by
    obtain ⟨s,r⟩ := step a v
    exact ⟨s,a,ha,r,v⟩
  obtain ⟨s,⟨x,hx,u,b⟩,r⟩ := exists_max_image T (fun t => key o t.val) (toFinite _) ne
  obtain ⟨y,hy,l,t⟩ := p _ ⟨x,hx,u⟩
  obtain ⟨c,hc⟩ := w.cancel_leader u l
  have z : w.series (x - α c*y) ∉ M := by
    rw [map_sub,series_scale,Submodule.sub_mem_iff_left _ (M.smul_mem _ t)]
    exact b
  obtain ⟨j,hj⟩ := step _ z
  exact hj.1 (hc _ (r j ⟨_,I.sub_mem hx (Ideal.mul_mem_left _ _ hy),hj,z⟩))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
