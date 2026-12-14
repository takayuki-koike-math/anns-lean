module

public import ANNS.ChapterI.HodgeWeightedSymbol

/-! # ANNS I.8.60 — exact Laplace symbol in every local frame, including degree zero
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

open ConnectionForms ExteriorSymbol
variable {p : ℕ}


variable (Y : Potential n r) (D : ∀ p,Chart n → Block (rank n r p))

def deltaMatrix (p : ℕ) : System n (rank n r (p+1)) (rank n r p) 1 :=
  (connectionMatrix p Y).dagger (D p) (D (p+1))

def laplaceMatrix : (p : ℕ) → System n (rank n r p) (rank n r p) 2
  | 0 => (deltaMatrix Y D 0).comp (connectionMatrix 0 Y)
  | p+1 => ((deltaMatrix Y D (p+1)).comp (connectionMatrix (p+1) Y)).plus
      ((connectionMatrix p Y).comp (deltaMatrix Y D p))

theorem laplaceMatrix_principal (hD : ∀ p,FrameWeight U (D p)) (hx : x ∈ U)
    (b : Frame n) (e : Gauge r) (ρ : ℂ)
    (h : ∀ p u v,gramPair (D p x) u v = ρ * formPair b e u v)
    (θ : Chart n →L[ℝ] ℝ) (p : ℕ) (v : Column n r p) :
    (laplaceMatrix Y D p).principal x (tuple θ) v =
      -(∑ i,θ (b i)^2) • v := by
  have hd (a) (w : Column n r (a+1)) : (deltaMatrix Y D a).principal x (tuple θ) w =
      -(contractMatrix r a (dualVector b θ) w) :=
    negative_contraction (hD a) hx Y θ b e ρ (h a) (h (a+1)) w
  cases p with
  | zero =>
    rw [laplaceMatrix,System.comp_principal,hd,connectionMatrix_principal,
      contractMatrix_wedge_zero,dualVector_eval,neg_smul]
  | succ p =>
    rw [laplaceMatrix,System.plus_principal,System.comp_principal,System.comp_principal,
      hd,hd,connectionMatrix_principal,connectionMatrix_principal,map_neg,← neg_add,
      contractMatrix_wedge_add,dualVector_eval,neg_smul]

end ANNS.Hodge
