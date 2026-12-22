module

public import ANNS.ChapterIII.SamuelPivotSource

/-! # ANNS III.2.71–72. Separating the initial monomial of a germ -/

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

def Above (o : MonomialOrder ι) (s : Multiset ι) (a : A) : Prop :=
  ∀ t, key o t ≤ key o s → w.op t a ∈ maximalIdeal A

theorem leading_monomial (o : MonomialOrder ι) (s : Multiset ι) :
    w.Leading o s (w.monomial s) :=
  ⟨fun h => (w.diagonal _ _).mp h rfl,fun _ e =>
    (w.diagonal _ _).mpr (fun q => e.ne (congrArg (key o) q))⟩

theorem leading_scale (p : w.Leading o s x) {c : ℂ} (e : c ≠ 0) :
    w.Leading o s (α c*x) := by
  have h := (isUnit_iff_ne_zero.mpr e).map α
  constructor
  · rw [w.scale,mul_comm]
    exact fun t => p.1 (SurfaceDescent.cancel_unit h t)
  intro t ht
  rw [w.scale]
  exact Ideal.mul_mem_left _ _ (p.2 t ht)

theorem leading_of_gap (p : w.Leading o s x) (e : w.Above o s (y-x)) :
    w.Leading o s y := by
  have h (t) (l : key o t ≤ key o s) : w.op t y - w.op t x ∈ maximalIdeal A := by
    change (w.series y - w.series x) t ∈ maximalIdeal A
    rw [← map_sub]
    exact e t l
  refine ⟨?_,fun t l => (Submodule.sub_mem_iff_left _ (p.2 _ l)).mp (h _ l.le)⟩
  intro q
  exact p.1 ((Submodule.sub_mem_iff_right _ q).mp (h _ le_rfl))

theorem gap_monomial (p : w.Leading o s x) :
    ∃ c : ℂ, c ≠ 0 ∧ w.Above o s (x - α c * w.monomial s) := by
  obtain ⟨c,h⟩ := w.cancel_leader p (w.leading_monomial o s)
  refine ⟨c,?_,h⟩
  rintro rfl
  exact p.1 (by simpa using h s le_rfl)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
