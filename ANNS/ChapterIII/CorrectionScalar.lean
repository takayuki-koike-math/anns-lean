module

public import ANNS.ChapterIII.QuadraticModel

/-! # ANNS III.1.14. Eliminating the pure and mixed normal terms on the real hyperplane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open Jet NormalCoordinates

namespace Adapted

variable (A : Adapted ρ x r)

/-- Throw away the imaginary part of the last coordinate before applying L. -/
def X : H (m+1) →L[ℝ] H (m+1) :=
  (A.L.toContinuousLinearMap.restrictScalars ℝ).comp ((horizontal m).comp (base m))

/-- Throw away the entire last coordinate. -/
def Z : H (m+1) →L[ℂ] H (m+1) := A.tang.comp (front m)

theorem X_horizontal (u : Base m) : A.X (horizontal m u) = A.L (horizontal m u) := by
  have h : base m (horizontal m u) = u := by
    rw [base_apply,front_horizontal,horizontal_last,ofReal_re]
  change A.L (horizontal m (base m (horizontal m u))) = _
  rw [h]

theorem X_I_horizontal (u : Base m) :
    A.X (I • horizontal m u) = I • A.tang u.1 := by
  change A.L (horizontal m (base m (I • horizontal m u))) = _
  rw [base_I_horizontal,L_apply,horizontal_last]
  simp only [horizontal_cast,ofReal_zero,zero_smul,add_zero]
  exact map_smul A.tang I u.1

theorem Z_horizontal (u : Base m) : A.Z (horizontal m u) = A.tang u.1 := by
  rw [Z,ContinuousLinearMap.comp_apply,front_horizontal]

def S (ρ : H (m+1) → ℝ) (x : H (m+1)) : RealBilin (m+1) := fderiv ℝ (fderiv ℝ ρ) x

/-- Double the terms containing a real normal argument before extracting
the pure part. This exactly compensates for projecting the imaginary normal to zero. -/
def adjusted : RealBilin (m+1) :=
  (2:ℝ) • ((S ρ x).bilinearComp A.X A.X) -
  (S ρ x).bilinearComp (A.Z.restrictScalars ℝ) (A.Z.restrictScalars ℝ)

theorem adjusted_eq (u v : H (m+1)) :
    A.adjusted u v = 2 * sndD ρ x (A.X u) (A.X v) - sndD ρ x (A.Z u) (A.Z v) := rfl

theorem adjusted_symm (hr : ContDiffAt ℝ 2 ρ x) :
    ∀ u v, A.adjusted u v = A.adjusted v u := by
  have h (u v) : sndD ρ x u v = sndD ρ x v u := hr.isSymmSndFDerivAt (by simp) u v
  intro u v
  rw [adjusted_eq,adjusted_eq,h (A.X u),h (A.Z u)]

def Q : ComplexBilin (m+1) := purePart A.adjusted

theorem Q_symm (hr : ContDiffAt ℝ 2 ρ x) : ∀ u v, A.Q u v = A.Q v u :=
  purePart_symm (A.adjusted_symm hr)

theorem Q_real (hr : ContDiffAt ℝ 2 ρ x) (u : Base m) :
    (A.Q (horizontal m u) (horizontal m u)).re =
      sndD ρ x (A.L (horizontal m u)) (A.L (horizontal m u)) - 2 * model r u := by
  rw [Q,purePart_real,adjusted_eq,adjusted_eq,X_horizontal,X_I_horizontal,
    map_smul,Z_horizontal,A.model_real hr]
  ring

end Adapted

end ANNS.ChapterIII.Hypersurface
