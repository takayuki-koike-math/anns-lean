module

public import ANNS.ChapterIII.RelativeCurvatureMatrix

/-! # ANNS III.2.109. Increasing order of the relative eigenvalues including multiplicities -/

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

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

theorem pull_columns (R B : Mat n) (σ : Fin n → Fin n) :
    pull R (B.submatrix id σ) = (pull R B).submatrix σ σ := by
  ext i j : 1
  rw [Matrix.submatrix_apply,← h_e (OneOne.pull R (B.submatrix id σ)) i j,← h_e (OneOne.pull R B) (σ i) (σ j),h_pull,h_pull]
  simp only [e,mulVec_single_one]
  rfl

theorem columns_diag (γ : Fin n → ℝ) (σ : Fin n → Fin n) (hσ : Function.Injective σ) :
    (diag γ).submatrix σ σ = diag (γ ∘ σ) := by
  ext i j : 1
  simp only [diag,Matrix.submatrix_apply,Matrix.diagonal_apply,Function.comp_apply,hσ.eq_iff]

def Coframe.reorder (d : Coframe G R) (σ : Equiv.Perm (Fin n)) : Coframe G R where
  B := d.B.submatrix id σ
  γ := d.γ ∘ σ
  unit := by
    rw [pull_columns,d.unit]
    ext i j : 1
    simp only [Matrix.submatrix_apply,Matrix.one_apply,σ.injective.eq_iff]
  spectrum := by rw [pull_columns,d.spectrum,columns_diag d.γ σ σ.injective]

def revIdx (n : ℕ) : Fin n ≃ Fin (Fintype.card (Fin n)) :=
  Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)

theorem revIdx_anti (n : ℕ) : Antitone (revIdx n) := by
  intro i j hij
  change j.rev.val ≤ i.rev.val
  exact Fin.rev_le_iff.mpr (by rwa [Fin.rev_rev])

def increasingFrame (hg : G.PosDef) (hr : R.IsHermitian) : Coframe G R :=
  (descendingFrame hg hr).reorder ((revIdx n).trans (Fintype.equivOfCardEq (Fintype.card_fin _)))

def eigen (hg : G.PosDef) (hr : R.IsHermitian) (i : Fin n) :=
  OrderedEigenvalues.relativeEigenvalues hr.transpose hg.transpose (revIdx n i)

theorem increasing_values (hg : G.PosDef) (hr : R.IsHermitian) :
    (increasingFrame hg hr).γ = eigen hg hr := by
  funext i
  simp only [increasingFrame,Coframe.reorder,descendingFrame,Function.comp_apply,
    Matrix.IsHermitian.eigenvalues,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem eigen_mono (hg : G.PosDef) (hr : R.IsHermitian) : Monotone (eigen hg hr) :=
  fun _ _ h ↦ OrderedEigenvalues.relativeEigenvalues_antitone hr.transpose hg.transpose (revIdx_anti n h)

theorem eigen_positive (hg : G.PosDef) (hr : R.PosDef) (i : Fin n) :
    0 < eigen hg hr.isHermitian i := by
  rw [← increasing_values]
  exact Coframe.positive _ hr i

end ANNS.ChapterIII.Bidegree.FiberHodge
