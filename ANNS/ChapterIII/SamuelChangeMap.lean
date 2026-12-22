module

public import ANNS.ChapterIII.SamuelChangeIdeal

/-! # ANNS III.2.71–72. Compatibility of the intrinsic ideal with stalk isomorphisms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}
variable {κ : Type} [Fintype κ] {w₁ : Axes α κ}

variable [IsLocalRing B] [IsNoetherianRing B] {e : A ≃+* B} (W : Axes β ι)

theorem Axes.pull_det [Fintype σ] [DecidableEq σ]
    (t : ∀ c, e (α c) = β c) (p : σ → Multiset ι) (z : σ → A) :
    e.toRingHom ((W.pull e t).table p z).det = (W.table p (e ∘ z)).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => W.pull_op t (p i) (z j))

include W

theorem minorIdeal_map (t : ∀ c, e (α c) = β c) (I : Ideal A) (k m r : ℕ) :
    Ideal.map e.toRingHom (minorIdeal α I k m r) =
      minorIdeal β (I.map e.toRingHom) k m r := by
  rw [(W.pull e t).intrinsic,W.intrinsic]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    refine Axes.minors_le.mpr fun p z h => ?_
    rw [Ideal.mem_comap,W.pull_det t]
    exact Axes.minors_le.mp le_rfl p _ (fun j => Ideal.mem_map_of_mem e.toRingHom (h j))
  refine Axes.minors_le.mpr fun p z h => ?_
  choose a ha g using fun i => (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp (h i)
  have l : z = e ∘ a := funext fun i => (g i).symm
  rw [l,← W.pull_det t]
  exact Ideal.mem_map_of_mem e.toRingHom (Axes.minors_le.mp le_rfl p a ha)

theorem minorIdeal_congr (t : ∀ c, e (α c) = β c) (I : Ideal A) {J : Ideal B}
    (u : I.map e.toRingHom = J) (k m r : ℕ) :
    minorIdeal β J k m r = Ideal.map e.toRingHom (minorIdeal α I k m r) := by
  rw [minorIdeal_map W t,u]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
