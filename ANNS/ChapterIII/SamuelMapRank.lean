module

public import ANNS.ChapterIII.SamuelMapAxes

/-! # ANNS III.2.71–72. Invariance of the profile under coordinate changes -/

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

variable [IsLocalRing A] [IsLocalRing B] {e : A ≃+* B}

variable [Fintype ι] [IsNoetherianRing A] [IsNoetherianRing B]
variable (w₁ : Axes β ι)

theorem Axes.pull_rows (p : ∀ z, e (α z) = β z) (I : Ideal A) (k : ℕ) :
    (w₁.pull e p).rows I k = w₁.rows (I.map e.toRingHom) k := by
  ext b
  rw [mem_rows,mem_rows]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨e a,Ideal.mem_map_of_mem e.toRingHom h,funext fun s => (w₁.pull_entry p _ a).symm⟩
  rintro ⟨y,h,rfl⟩
  obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h
  exact ⟨a,ha,funext fun s => w₁.pull_entry p _ a⟩

include w₁ in
theorem profile_map (p : ∀ z, e (α z) = β z) (I : Ideal A) :
    profile β (I.map e.toRingHom) = profile α I := by
  funext k
  rw [← w₁.rank,← (w₁.pull e p).rank,w₁.pull_rows]

omit [IsNoetherianRing A] [IsNoetherianRing B] in
theorem Axes.symm (w : Axes α ι) (p : ∀ z, e (α z) = β z) :
    Nonempty (Axes β ι) :=
  ⟨w.pull e.symm fun z => by rw [← p,RingEquiv.symm_apply_apply]⟩

include w₁ in
theorem profile_congr (p : ∀ z, e (α z) = β z) (I : Ideal A) {J : Ideal B}
    (h : I.map e.toRingHom = J) : profile β J = profile α I := by
  rw [← h]
  exact profile_map w₁ p I

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
