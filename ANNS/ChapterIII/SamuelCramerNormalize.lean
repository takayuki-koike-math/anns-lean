module

public import ANNS.ChapterIII.SamuelCramerMatrix

/-! # ANNS III.2.71–72. Cramer expressions for the normalized entries -/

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

namespace Axes

/-- Normalize Taylor columns by the inverse of their germ-level pivot matrix. -/
def normalized (w : Axes α ι) (p : σ → Multiset ι) (z : σ → A) (j : σ) (s : Multiset ι) :=
  Matrix.vecMul (fun i => w.op s (z i)) (w.table p z)⁻¹ j

theorem normalized_sum (j : σ) (s : Multiset ι) :
    w.normalized p z j s = ∑ i, w.op s (z i) * (w.table p z)⁻¹ i j := rfl

theorem normalized_slot (a₀ : IsUnit (w.table p z).det) (i j : σ) :
    w.normalized p z j (p i) = if i = j then 1 else 0 := by
  change (w.table p z * (w.table p z)⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv _ a₀,Matrix.one_apply]

def residueColumn (w : Axes α ι) (p : σ → Multiset ι) (z : σ → A) (a : A)
    (s : Multiset ι) :=
  w.op s a - ∑ j, w.normalized p z j s * w.op (p j) a

theorem residue_slot (a₀ : IsUnit (w.table p z).det) (a : A) (i : σ) :
    w.residueColumn p z a (p i) = 0 := by
  simp [residueColumn,w.normalized_slot a₀,ite_mul]

theorem det_change (a₀ : IsUnit (w.table p z).det) (j : σ) (s : Multiset ι) :
    (w.table (Function.update p j s) z).det =
      w.normalized p z j s * (w.table p z).det := by
  have e : w.table (Function.update p j s) z =
      (w.table p z).updateRow j (fun i => w.op s (z i)) := by
    ext i l
    rw [Matrix.updateRow_apply]
    by_cases v : i = j <;> simp [v,table]
  rw [e,replace_det _ a₀]
  rfl

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
