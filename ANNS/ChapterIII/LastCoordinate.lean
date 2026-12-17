module

public import ANNS.ChapterIII.NormalStretch

/-! # ANNS III.1.14. Separating the last imaginary coordinate -/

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

abbrev Base (m : ℕ) := H m × ℝ

def front (m : ℕ) : H (m+1) →L[ℂ] H m :=
  ContinuousLinearMap.pi fun j : Fin m ↦ ContinuousLinearMap.proj j.castSucc

def lastCoord (m : ℕ) : H (m+1) →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.last m)

def base (m : ℕ) : H (m+1) →L[ℝ] Base m :=
  ((front m).restrictScalars ℝ).prod (reCLM.comp ((lastCoord m).restrictScalars ℝ))

def height (m : ℕ) : H (m+1) →L[ℝ] ℝ := imCLM.comp ((lastCoord m).restrictScalars ℝ)

def horizontal (m : ℕ) : Base m →L[ℝ] H (m+1) :=
  ContinuousLinearMap.pi (fun j ↦ Fin.lastCases (motive := fun _ ↦ Base m →L[ℝ] ℂ)
    (ofRealCLM.comp (ContinuousLinearMap.snd ℝ (H m) ℝ))
    (fun i ↦ (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (H m) ℝ)) j)

def vertical (m : ℕ) : H (m+1) := I • e (Fin.last m)

def assemble (m : ℕ) : (Base m × ℝ) →L[ℝ] H (m+1) :=
  ((horizontal m).comp (ContinuousLinearMap.fst ℝ (Base m) ℝ)) +
  (ContinuousLinearMap.snd ℝ (Base m) ℝ).smulRight (vertical m)

theorem front_apply (w : H (m+1)) (j : Fin m) : front m w j = w j.castSucc := rfl
theorem base_apply (w : H (m+1)) : base m w = (front m w,(w (Fin.last m)).re) := rfl
theorem height_apply (w : H (m+1)) : height m w = (w (Fin.last m)).im := rfl
theorem horizontal_cast (u : Base m) (j : Fin m) : horizontal m u j.castSucc = u.1 j := by
  simp [horizontal]
theorem horizontal_last (u : Base m) : horizontal m u (Fin.last m) = (u.2:ℂ) := by
  simp [horizontal]
theorem front_horizontal (u : Base m) : front m (horizontal m u) = u.1 :=
  funext (horizontal_cast u)
theorem height_horizontal (u : Base m) : height m (horizontal m u) = 0 := by
  rw [height_apply,horizontal_last,ofReal_im]

theorem assemble_apply (p : Base m × ℝ) : assemble m p = horizontal m p.1 + p.2 • vertical m := rfl

theorem assemble_cast (p : Base m × ℝ) (j : Fin m) : assemble m p j.castSucc = p.1.1 j := by
  simp [assemble_apply,horizontal_cast,vertical,e,Fin.castSucc_ne_last]

theorem assemble_last (p : Base m × ℝ) :
    assemble m p (Fin.last m) = (p.1.2:ℂ) + p.2 * I := by
  simp [assemble_apply,horizontal_last,vertical,e,real_smul]

theorem base_assemble (p : Base m × ℝ) : base m (assemble m p) = p.1 := by
  rw [base_apply,show front m (assemble m p) = p.1.1 from funext (assemble_cast p),assemble_last]
  simp

theorem height_assemble (p : Base m × ℝ) : height m (assemble m p) = p.2 := by
  rw [height_apply,assemble_last]
  simp

theorem assemble_split (w : H (m+1)) : assemble m (base m w,height m w) = w := by
  ext i
  induction i using Fin.lastCases
  · rw [assemble_last,base_apply,height_apply,re_add_im]
  · rw [assemble_cast];rfl

theorem base_I_horizontal (u : Base m) : base m (I • horizontal m u) = (I • u.1,0) := by
  rw [base_apply,map_smul,front_horizontal,Pi.smul_apply,horizontal_last,smul_eq_mul]
  simp

end ANNS.ChapterIII.Hypersurface
