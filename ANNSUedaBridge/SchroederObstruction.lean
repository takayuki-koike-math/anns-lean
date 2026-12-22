module

public import ANNSUedaBridge.SchroederFixedJet

/-! # ANNS IV.8.11. Obstruction class for a prescribed conjugating jet -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {p q s : Series} {l a b : ℂ} {u : Jet n}

/-- The (n-1)-jet is fixed before making any correction. The compatibility
condition is imposed only below n, even in the resonant case. -/
structure Fixed (p : Series) (l : ℂ) (u : Jet n) : Prop where
  degree : 2 ≤ n
  nonzero : l ≠ 0
  origin : p.coeff 0 = 0
  multiplier : p.coeff 1 = l
  zero : (lift u 0).coeff 0 = 0
  one : (lift u 0).coeff 1 = 1
  agrees : Conjugates p l (lift u 0) n

/-- The scalar appearing in (318). -/
def remainder (p : Series) (u : Jet n) : ℂ :=
  nonlinear p.coeff (lift u 0).coeff n

def obs (p : Series) (l : ℂ) (u : Jet n) : H1 l n :=
  obstruction l n (remainder p u)

/-- Extension by a specified coefficient, formulated on the compositions. -/
def ExtendsBy (p : Series) (l : ℂ) (u : Jet n) (a : ℂ) : Prop :=
  Conjugates p l (lift u a) (n+1)

theorem fixed_of_representative (hn : 2 ≤ n) (hl : l ≠ 0) (hp : p.coeff 0 = 0)
    (hm : p.coeff 1 = l) (hq : q.coeff 0 = 0) (ht : q.coeff 1 = 1)
    (v : Conjugates p l q n) : Fixed p l (jet n q) := by
  exact ⟨hn,hl,hp,hm,
    (lift_lt _ _ (by omega : 0 < n)).trans hq,
    (lift_lt _ _ (by omega : 1 < n)).trans ht, v.of_jet (jet_lift _ _)⟩

namespace Fixed
variable (v : Fixed p l u)
include v

theorem lower (e : jet n q = u) : Conjugates p l q n :=
  v.agrees.of_jet (e.trans (jet_lift _ _).symm)

theorem normalized (e : jet n q = u) : q.coeff 0 = 0 ∧ q.coeff 1 = 1 := by
  have h := v.degree
  have h' : ∀ j < n, q.coeff j = (lift u 0).coeff j :=
    fun _ hj => (of_jet_eq e hj).trans (lift_lt u 0 hj).symm
  exact ⟨(h' 0 (by omega)).trans v.zero, (h' 1 (by omega)).trans v.one⟩

/-- Both compositions change at degree n. Nothing above degree n is used. -/
theorem change (e : jet n q = u) :
    defect p l q n = remainder p u - (l^n - l) * q.coeff n := by
  rw [defect_eq v.multiplier q (by have := v.degree; omega), remainder]
  exact congrArg (· - (l^n - l) * q.coeff n) (depends_on_earlier _
    (fun _ hj => (of_jet_eq e hj).trans (lift_lt u 0 hj).symm))

theorem canonical : defect p l (lift u 0) n = remainder p u := by
  rw [v.change (jet_lift _ _), lift_at, mul_zero, sub_zero]

/-- The negative sign for the inverse comparison. -/
theorem normalized_change_of_lift (e : jet n q = u) :
    defect p l q n / l = remainder p u / l - delta l n (q.coeff n) := by
  rw [v.change e, normalized_change v.degree v.nonzero]

theorem class_of_lift (e : jet n q = u) :
    obstruction l n (defect p l q n) = obs p l u := by
  rw [v.change e, obstruction_change v.degree v.nonzero, obs]

theorem independent (e : jet n q = u) (d : jet n s = u) :
    obstruction l n (defect p l q n) = obstruction l n (defect p l s n) :=
  (v.class_of_lift e).trans (v.class_of_lift d).symm

theorem lift_iff (e : jet n q = u) :
    Conjugates p l q (n+1) ↔ (l^n - l) * q.coeff n = remainder p u := by
  rw [(v.lower e).succ_iff, v.change e, sub_eq_zero, eq_comm]

/-- Equation (319) with no nonresonance hypothesis. -/
theorem equation : ExtendsBy p l u b ↔ (l^n - l) * b = remainder p u := by
  rw [ExtendsBy, v.lift_iff (jet_lift _ _), lift_at]

theorem zero_iff : obs p l u = 0 ↔ ∃ b, ExtendsBy p l u b := by
  rw [obs, obstruction_zero_iff v.degree v.nonzero]
  exact exists_congr fun _ => v.equation.symm

theorem zero_iff_lift : obs p l u = 0 ↔ ∃ q, jet n q = u ∧ Conjugates p l q (n+1) := by
  rw [v.zero_iff]
  refine ⟨fun ⟨b,hb⟩ => ⟨lift u b, jet_lift _ _, hb⟩, ?_⟩
  rintro ⟨q,e,h⟩
  exact ⟨q.coeff n, v.equation.mpr ((v.lift_iff e).mp h)⟩

theorem difference_iff (ha : ExtendsBy p l u a) :
    ExtendsBy p l u b ↔ b - a ∈ LinearMap.ker (delta l n) :=
  v.equation.trans (correction_iff_sub_mem v.degree v.nonzero (v.equation.mp ha))

theorem differences (ha : ExtendsBy p l u a) :
    (fun b => b - a) '' {b | ExtendsBy p l u b} = ↑(LinearMap.ker (delta l n)) := by
  ext x
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (v.difference_iff ha).mp hb
  · intro hx
    refine ⟨x + a, (v.difference_iff ha).mpr ?_, add_sub_cancel_right _ _⟩
    rwa [add_sub_cancel_right]

theorem nonresonant (h : l^(n-1) ≠ 1) :
    ExtendsBy p l u b ↔ b = remainder p u / (l^n - l) :=
  v.equation.trans (correction_iff_nonresonant v.degree v.nonzero h)

theorem resonant (h : l^(n-1) = 1) :
    ExtendsBy p l u b ↔ remainder p u = 0 :=
  v.equation.trans (correction_iff_resonant v.degree h)

end Fixed

end ANNS.ChapterIV.Conjugacy
