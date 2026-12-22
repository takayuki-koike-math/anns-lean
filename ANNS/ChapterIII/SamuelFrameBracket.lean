module

public import ANNS.ChapterIII.MarkedLoweringFinite

/-! # ANNS III.2.71–72. Commuting coordinate derivations -/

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

def bracket (p q : FieldDer α) : FieldDer α where
  op := (p.op.comp q.op) - (q.op.comp p.op)
  leibniz := by
    intro a b
    change p (q (a*b)) - q (p (a*b)) =
      a * (p (q b) - q (p b)) + b * (p (q a) - q (p a))
    rw [q.mul,p.mul,p.add,q.add,p.mul,p.mul,q.mul,q.mul]
    ring
  constant := by
    intro z
    change p (q (α z)) - q (p (α z)) = 0
    rw [q.constant,p.constant,p.zero,q.zero,sub_zero]

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]

/-- Coordinate derivations commute on a local ring with coefficient field. -/
theorem commute (w : Frame α (maximalIdeal A) ι) (c : Coeff α) :
    LeftCommutative (fun i a => w.dir i a) := by
  constructor
  intro i j a
  apply sub_eq_zero.mp
  change bracket (w.dir i) (w.dir j) a = 0
  rw [w.expansion c]
  apply Finset.sum_eq_zero
  intro l _
  have h : bracket (w.dir i) (w.dir j) (w.coord l) = 0 := by
    change w.dir i (w.dir j (w.coord l)) - w.dir j (w.dir i (w.coord l)) = 0
    rw [w.delta,w.delta]
    split_ifs <;> simp [FieldDer.one,FieldDer.zero]
  rw [h,zero_mul]

/-- A coordinate frame with commuting derivations. -/
structure Axes (α : ℂ →+* A) (ι : Type) [Fintype ι] extends Frame α (maximalIdeal A) ι where
  coeff : Coeff α

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
