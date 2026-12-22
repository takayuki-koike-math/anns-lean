module

public import ANNS.ChapterIII.KazamaRestriction

/-! # ANNS III.2.200. Discs and punctured discs. The constants survive in every quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
variable {W : Opens ℂ} {r s : ℝ}

/-- The parameter punct is true when the origin is removed. -/
def disc (punct : Bool) (r : ℝ) : Opens ℂ :=
  (⟨ball 0 r,isOpen_ball⟩ : Opens ℂ) ⊓ if punct then starPlane else ⊤

variable {b : Bool}

theorem mem_disc : z ∈ disc b r ↔ ‖z‖ < r ∧ (b = true → z ≠ 0) := by
  cases b <;> simp [disc,star_mem]

theorem full_disc (r : ℝ) : (disc false r : Set ℂ) = ball 0 r := by
  ext z
  simp [mem_disc]

theorem from_star (hz : z ≠ 0) (h : ‖z‖ < r) : z ∈ disc b r :=
  mem_disc.mpr ⟨h,fun _ => hz⟩

theorem narrow (b : Bool) (h : s ≤ r) : disc b s ≤ disc b r := by
  intro z hz
  have m := mem_disc.mp hz
  exact mem_disc.mpr ⟨m.1.trans_le h,m.2⟩

theorem delete_zero (r : ℝ) : disc true r ≤ disc false r :=
  fun _ hz => mem_disc.mpr ⟨(mem_disc.mp hz).1,by simp⟩

theorem stable_disc (hu : ‖u‖ = 1) (b : Bool) (r : ℝ) : stable u (disc b r) := by
  intro z hz
  obtain ⟨a,c⟩ := mem_disc.mp hz
  exact mem_disc.mpr ⟨by rw [norm_mul,hu,one_mul];exact a,fun e => mul_ne_zero (nonzero hu) (c e)⟩

def constSection (U : Opens ℂ) : ℂ →L[ℂ] Space U :=
  ContinuousLinearMap.toSpanSingleton ℂ (element (U:=U) (f:=fun _ => 1) analyticOnNhd_const)

theorem const_eval (U : Opens ℂ) (c : ℂ) (x : U) : values U (constSection U c) x = c :=
  mul_one c

def constClass (p : stable u U) : ℂ →L[ℂ] Coker p := (proj p).comp (constSection U)

theorem res_const (p : stable u U) (q : stable u V) (h : V ≤ U) (c : ℂ) :
    res p q h (constClass p c) = constClass q c := by
  change proj q (cut h (constSection U c)) = proj q (constSection V c)
  exact congrArg (proj q) (values_ext (fun z => by rw [cut_eval,const_eval,const_eval]))

theorem as_punctured (f : Space (disc b r)) :
    Punctured r (extend (values (disc b r) f)) :=
  fun z hz t => analytic f z (from_star hz t)

theorem const_injective (hu : ‖u‖ = 1) (hr : 0 < r) (b : Bool) :
    Injective (constClass (stable_disc hu b r)) := by
  intro a c e
  rw [← sub_eq_zero,← map_sub] at e
  let p := stable_disc hu b r
  obtain ⟨f,h⟩ := (Submodule.Quotient.mk_eq_zero (operator p).range).mp
    (show Submodule.Quotient.mk (constSection (disc b r) (a-c)) = 0 from e)
  apply sub_eq_zero.mp
  apply constant_obstruction hr (as_punctured f) hu
  intro z hz t
  have m : z ∈ disc b r := from_star hz t
  rw [extend_eq _ (p z m),extend_eq _ m]
  change values (disc b r) (operator p f) ⟨z,m⟩ = a-c
  change operator p f = _ at h
  rw [h,const_eval]

end ANNS.ChapterIII.Kazama

