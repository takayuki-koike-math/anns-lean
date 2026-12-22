module

public import ANNS.ChapterIII.SamuelCramerNormalize

/-! # ANNS III.2.71–72. The bordered determinant represents a residual column -/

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

variable [Fintype σ] [DecidableEq σ]

def appendOne {X : Type} (q : σ → X) (x : X) : σ ⊕ Unit → X :=
  Sum.elim q (fun _ => x)

omit [Fintype ι] [DecidableEq σ] in
theorem grade_append (p : σ → Multiset ι) (s : Multiset ι) :
    grade (appendOne p s) = grade p + s.card := by
  rw [grade,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit)]
  rfl

theorem Axes.det_append (a₀ : IsUnit (w.table p z).det) (a : A) (s : Multiset ι) :
    (w.table (appendOne p s) (appendOne z a)).det =
      w.residueColumn p z a s * (w.table p z).det := by
  have e : w.table (appendOne p s) (appendOne z a) =
      Matrix.fromBlocks (w.table p z) (Matrix.of fun i (_ : Unit) => w.op (p i) a)
        (Matrix.of fun (_ : Unit) j => w.op s (z j)) (Matrix.of fun _ _ => w.op s a) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [e,bordered_det _ a₀]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
