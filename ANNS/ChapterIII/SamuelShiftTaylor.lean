module

public import ANNS.ChapterIII.SamuelShiftLeading

/-! # ANNS III.2.71–72. Multiplication by a coordinate and the derivative array of a germ -/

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

namespace Axes

def series : A →+ (Multiset ι → A) where
  toFun a s := w.op s a
  map_zero' := funext fun s => w.zero s
  map_add' a b := funext fun s => w.add s a b

theorem series_value (a : A) (s : Multiset ι) : w.series a s = w.op s a := rfl

theorem series_scale (z : ℂ) (a : A) : w.series (α z * a) = α z • w.series a :=
  funext fun s => w.scale s z a

theorem series_weight (h : a ∈ P^k) : Weight P k (w.series a) := by
  apply Weight.of_low
  intro s hs
  exact w.estimate s (by rw [Nat.sub_add_cancel hs.le]; exact h)

theorem series_coord (i : ι) (a : A) :
    w.series (w.coord i*a) = w.coord i • w.series a + pushVar i (w.series a) := by
  funext s
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : i ∈ s
  · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [push_cons]
    exact w.next _ _ _
  rw [push_miss h,add_zero]
  exact w.miss h _

theorem push_series (i : ι) (a : A) :
    pushVar i (w.series a) = w.series (w.coord i*a) - w.coord i • w.series a := by
  rw [series_coord,add_sub_cancel_left]

theorem lead_head (o : MonomialOrder ι) (e : w.Leading o s a) :
    HeadAt o s (w.series a) :=
  ⟨not_not.mp (fun h => e.1 h),e.2⟩

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
