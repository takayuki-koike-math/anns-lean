module

public import ANNS.ChapterIII.SamuelHeadOrder

/-! # ANNS III.2.71–72. Removing a common nonzero factor in arbitrary-precision approximations -/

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

open scoped Pointwise

namespace Axes

theorem cancel_weight (p : w.Leading o s x)
    (h : Weight (maximalIdeal A) (s.card+n) (x • t₀)) :
    Weight (maximalIdeal A) n t₀ := by
  apply Weight.of_low
  intro i l
  apply w.cancel_order p
  rw [← Nat.add_sub_assoc l.le]
  exact h i

include w in
theorem cancel_approx (o : MonomialOrder ι) (e : x ≠ 0)
    (h : x • t₀ ∈ approx (maximalIdeal A) (x • M)) :
    t₀ ∈ approx (maximalIdeal A) M := by
  obtain ⟨s,p⟩ := w.has_leading o e
  apply approx_iff.mpr
  intro k
  obtain ⟨y,a,r⟩ := approx_get h (s.card+k)
  obtain ⟨z,b,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y x M).mp a
  rw [← smul_sub] at r
  exact near_iff.mpr ⟨z,b,w.cancel_weight p r⟩

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
