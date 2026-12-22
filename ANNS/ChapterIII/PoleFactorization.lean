module

public import ANNS.ChapterIII.JetCochains

/-! # ANNS V.4.6. Extending the difference of two flat principal parts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J n)
variable {ρ t a : J → J → X → ℂ}
variable {P B}

/-- Geometric sum, including its value at one. -/
def geometric : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k+1, u => 1 + u * geometric k u

@[simp] theorem geometric_one (k : ℕ) : geometric k 1 = k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih => simp [geometric,ih,add_comm]

theorem geometric_mul (k : ℕ) (u : ℂ) :
    (u-1) * geometric k u = u^k - 1 := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [geometric,pow_succ]
    linear_combination u * ih

theorem geometric_good {u : X → ℂ} (hu : A.Good u x) (k : ℕ) :
    A.Good (fun y => geometric k (u y)) x := by
  induction k with
  | zero => exact analyticAt_const
  | succ k ih =>
    exact good_add (show A.Good (fun _ => (1:ℂ)) x from analyticAt_const)
      (good_mul hu ih)

def ratio (m : ℕ) (w d : ℂ) : ℂ := 1 + w^m * d

def principal (m : ℕ) (w : ℂ) : ℂ := (w^m)⁻¹

def regularPart (m : ℕ) (w d : ℂ) : ℂ :=
  -d * geometric m (ratio m w d) * principal m (ratio m w d)

theorem ratio_zero (hm : 0 < m) (d : ℂ) : ratio m 0 d = 1 := by
  rw [ratio,zero_pow hm.ne',zero_mul,add_zero]

theorem regular_zero (hm : 0 < m) (d : ℂ) : regularPart m 0 d = -(m:ℂ)*d := by
  rw [regularPart,ratio_zero hm,geometric_one,principal,one_pow,inv_one]
  ring

theorem ratio_eq {u v d : ℂ} (h : v-u = u^(m+1)*d) : v = u * ratio m u d := by
  rw [pow_succ] at h
  rw [ratio]
  linear_combination h

theorem regular_eq {u v d : ℂ} (h : v-u = u^(m+1)*d)
    (hu : u ≠ 0) (hr : ratio m u d ≠ 0) :
    regularPart m u d = principal m v - principal m u := by
  rw [ratio_eq h,regularPart,principal,principal,principal,mul_pow]
  have he := geometric_mul m (ratio m u d)
  rw [show ratio m u d - 1 = u^m*d by unfold ratio; ring] at he
  field_simp
  linear_combination -he

theorem ratio_good {u d : X → ℂ} (hu : A.Good u x) (hd : A.Good d x) (m : ℕ) :
    A.Good (fun y => ratio m (u y) (d y)) x :=
  good_add (show A.Good (fun _ => (1:ℂ)) x from analyticAt_const)
    (good_mul (good_pow hu m) hd)

theorem reciprocal_good {u : X → ℂ} (hu : A.Good u x) (hn : u x ≠ 0) :
    A.Good (fun y => (u y)⁻¹) x :=
  hu.postcomp (analyticAt_id.inv hn)

theorem regular_good {u d : X → ℂ} (hm : 0 < m) (hu : A.Good u x) (hd : A.Good d x)
    (hz : u x = 0) :
    A.Good (fun y => regularPart m (u y) (d y)) x := by
  have hr := ratio_good hu hd m
  have hn : ratio m (u x) (d x) ≠ 0 := by rw [hz,ratio_zero hm]; exact one_ne_zero
  exact good_mul (good_mul hd.negative (geometric_good hr m))
    (reciprocal_good (good_pow hr m) (pow_ne_zero _ hn))

end ANNS.ChapterIII.UedaLevi
