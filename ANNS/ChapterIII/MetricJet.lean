module

public import ANNS.ChapterIII.WirtingerProducts

/-! # ANNS III.1.9. The (1,0) derivative of a Hermitian form and its symmetries -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

def Smooth (a : H n → Mat n) (x : H n) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun y ↦ a y i j) x

def RealNear (a : H n → Mat n) (x : H n) : Prop :=
  ∀ᶠ y in 𝓝 x, (a y).IsHermitian

def jetMatrix (a : H n → Mat n) (x u : H n) : Mat n :=
  Matrix.of fun j k ↦ D (fun y ↦ a y j k) x u

def jet (a : H n → Mat n) (x u v w : H n) : ℂ := h (jetMatrix a x u) v w

/-- Symmetry of ∂hⱼₖ/∂zˡ in the differentiating direction and the first slot. -/
def SymmetricJet (a : H n → Mat n) (x : H n) : Prop :=
  ∀ u v w, jet a x u v w = jet a x v u w

theorem jet_e (a : H n → Mat n) (x u : H n) (j k : Fin n) :
    jet a x u (e j) (e k) = D (fun y ↦ a y j k) x u := by
  rw [jet,h_e]; rfl

theorem hs (A : Mat n) (u v : H n) :
    h A u v = ∑ j, ∑ k, A j k * u j * conj (v k) := by
  simp only [h_matrix,mulVec,dotProduct,Finset.mul_sum,Pi.star_apply,star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem jet_add (a : H n → Mat n) (x u u' v w : H n) :
    jet a x (u+u') v w = jet a x u v w + jet a x u' v w := by
  simp only [jet,hs,jetMatrix,of_apply,D_add,add_mul,Finset.sum_add_distrib]

theorem jet_smul (a : H n → Mat n) (x u v w : H n) (c : ℂ) :
    jet a x (c • u) v w = c * jet a x u v w := by
  simp only [jet,hs,jetMatrix,of_apply,D_smul,Finset.mul_sum,mul_assoc]

theorem jet_add₂ (a : H n → Mat n) (x u v v' w : H n) :
    jet a x u (v+v') w = jet a x u v w + jet a x u v' w :=
  h_add_left _ _ _ _

theorem jet_smul₂ (a : H n → Mat n) (x u v w : H n) (c : ℂ) :
    jet a x u (c • v) w = c * jet a x u v w := h_left _ _ _ _

theorem jet_smul₃ (a : H n → Mat n) (x u v w : H n) (c : ℂ) :
    jet a x u v (c • w) = conj c * jet a x u v w := h_right _ _ _ _

theorem jet_components (a : H n → Mat n) (x u v w : H n) :
    jet a x u v w =
      ∑ j, ∑ k, D (fun y ↦ a y j k) x u * v j * conj (w k) := hs _ _ _

theorem Smooth.diff (ha : Smooth a x) (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ a y i j) x := (ha i j).differentiableAt (by simp)

theorem Smooth.h (ha : Smooth a x) (u v : H n) :
    ContDiffAt ℝ ∞ (fun y ↦ OneOne.h (a y) u v) x := by
  simp only [hs]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  exact fun j _ ↦ ((ha i j).mul contDiffAt_const).mul contDiffAt_const

end ANNS.ChapterIII.NormalCoordinates
