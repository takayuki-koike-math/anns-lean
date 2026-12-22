module

public import ANNSUedaBridge.SchroederCorrection

/-! # ANNS IV.8.11. A fixed jet and all its lifts one degree further -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

/-- A jet of degree strictly less than n. The entries are the Taylor
coefficients, including the constant term. -/
abbrev Jet (n : ℕ) := Fin n → ℂ

variable {n i : ℕ} {p q s : Series} {l a b : ℂ} {u : Jet n}

/-- Discard all coefficients from n onwards. -/
def jet (n : ℕ) (q : Series) : Jet n := fun j => q.coeff j.val

/-- Polynomial lift with a specified next coefficient. -/
def lift (u : Jet n) (a : ℂ) : Series :=
  expansion fun j => if h : j < n then u ⟨j,h⟩ else if j = n then a else 0

theorem lift_lt (u : Jet n) (a : ℂ) (hi : i < n) :
    (lift u a).coeff i = u ⟨i,hi⟩ := by
  rw [lift, expansion_coeff]
  exact dite_eq_left hi

theorem lift_at (u : Jet n) (a : ℂ) : (lift u a).coeff n = a := by
  rw [lift, expansion_coeff]
  simp

theorem lift_gt (u : Jet n) (a : ℂ) (hi : n < i) :
    (lift u a).coeff i = 0 := by
  rw [lift, expansion_coeff]
  simp [not_lt.mpr hi.le, hi.ne']

theorem jet_lift (u : Jet n) (a : ℂ) : jet n (lift u a) = u :=
  funext fun j => lift_lt u a j.isLt

theorem of_jet_eq (e : jet n q = u) (hi : i < n) :
    q.coeff i = u ⟨i, hi⟩ :=
  congrFun e ⟨i,hi⟩

/-- Every lift is obtained by choosing one complex number, modulo order n+1. -/
theorem jet_succ_eq_lift (e : jet n q = u) :
    jet (n + 1) q = jet (n + 1) (lift u (q.coeff n)) := by
  funext i
  change q.coeff i.val = (lift _ _).coeff i.val
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h | h
  · rw [of_jet_eq e h, lift_lt _ _ h]
  · rw [h, lift_at]

theorem jet_succ_eq_iff (e : jet n q = u) (d : jet n s = u) :
    jet (n + 1) q = jet (n + 1) s ↔ q.coeff n = s.coeff n := by
  refine ⟨fun h => congrFun h ⟨n, Nat.lt_succ_self n⟩, fun h => ?_⟩
  rw [jet_succ_eq_lift e, jet_succ_eq_lift d, h]

/-- Agreement of the two composed series through order n-1. -/
def Conjugates (p : Series) (l : ℂ) (q : Series) (n : ℕ) : Prop :=
  jet n (p.comp q) = jet n (q.compContinuousLinearMap (dilation l))

/-- Coefficient of f(h(w)) - h(l w). -/
def defect (p : Series) (l : ℂ) (q : Series) (i : ℕ) : ℂ :=
  (p.comp q).coeff i - (q.compContinuousLinearMap (dilation l)).coeff i

theorem conjugates_iff : Conjugates p l q n ↔ ∀ i < n, defect p l q i = 0 := by
  constructor
  · intro h i hi
    exact sub_eq_zero.mpr (congrFun h ⟨i,hi⟩)
  · intro h
    exact funext fun i => sub_eq_zero.mp (h i i.isLt)

theorem defect_eq (hp : p.coeff 1 = l) (q : Series) (hi : 0 < i) :
    defect p l q i = nonlinear p.coeff q.coeff i - (l^i - l) * q.coeff i := by
  rw [defect, composition _ _ hi, dilation_coeff, hp]
  ring

theorem defect_below (e : jet n q = jet n s) (p : Series) (l : ℂ) (hi : i < n) :
    defect p l q i = defect p l s i := by
  have g : ∀ j < n, q.coeff j = s.coeff j := fun j hj => congrFun e ⟨j,hj⟩
  unfold defect
  rw [dilation_coeff, dilation_coeff, g i hi]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · rw [comp_zero, comp_zero]
  · rw [composition _ _ pos, composition _ _ pos, g i hi,
      depends_on_earlier p.coeff (n := i) (fun j hj => g j (lt_trans hj hi))]

theorem Conjugates.of_jet (v : Conjugates p l q n) (e : jet n s = jet n q) :
    Conjugates p l s n := by
  rw [conjugates_iff] at *
  exact fun i hi => (defect_below e _ _ hi).trans (v i hi)

theorem Conjugates.succ_iff (v : Conjugates p l q n) :
    Conjugates p l q (n + 1) ↔ defect p l q n = 0 := by
  rw [conjugates_iff]
  refine ⟨fun h => h n (by omega), fun h i hi => ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t | rfl
  · exact (conjugates_iff.mp v) _ t
  · exact h

end ANNS.ChapterIV.Conjugacy
