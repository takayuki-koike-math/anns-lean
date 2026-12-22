module

public import ANNS.ChapterIII.MetricLefschetz
public import ANNS.ChapterIII.MetricOrder

/-! # ANNS III.2.105. Smooth determinants and inverse co-metrics for a varying Hermitian form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

abbrev Entries (n : ℕ) := Fin n → Fin n → ℂ

def entries (A : Mat n) : Entries n := fun i j ↦ A i j

theorem recover_entries (A : Mat n) : Matrix.of (entries A) = A := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {F : E → Mat n}

def SmoothAt (F : E → Mat n) (x : E) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun y ↦ F y i j) x

theorem smooth_of (M : Entries n) : SmoothAt Matrix.of M := by
  intro i j
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := M)) i)) j

theorem SmoothAt.coord (h : SmoothAt F x) :
    ContDiffAt ℝ ∞ (fun y ↦ entries (F y)) x :=
  contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (h i)

theorem SmoothAt.det (h : SmoothAt F x) :
    ContDiffAt ℝ ∞ (fun y ↦ (F y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ h _ _)

theorem SmoothAt.adj (h : SmoothAt F x) :
    SmoothAt (fun y ↦ (F y).adjugate) x := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply SmoothAt.det
  intro k l
  simp only [Matrix.updateRow_apply]
  by_cases e : k = j
  · simp only [ite_eq_left e]
    exact contDiffAt_const
  · simp only [ite_eq_right e]
    exact h k l

theorem SmoothAt.inv (h : SmoothAt F x) (hn : (F x).det ≠ 0) :
    SmoothAt (fun y ↦ (F y)⁻¹) x := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (h.det.inv hn).mul (h.adj i j)

theorem SmoothAt.dual (h : SmoothAt F x) (ha : (F x).PosDef) :
    SmoothAt (fun y ↦ ((F y)ᵀ)⁻¹) x :=
  SmoothAt.inv (F := fun y ↦ (F y)ᵀ) (fun i j ↦ h j i) ha.transpose.det_pos.ne'

end ANNS.ChapterIII.Bidegree.FiberHodge
