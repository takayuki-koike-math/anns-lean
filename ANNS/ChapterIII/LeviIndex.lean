module

public import ANNS.ChapterIII.LeviPositivePlanes

/-! # ANNS III.2.150. The number of positive or nonnegative eigenvalues and the dimensions of planes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent OneOne Hypersurface Sylvester Set Filter Matrix
open scoped ContDiff Topology Matrix ComplexConjugate ComplexOrder
variable {n m k q : ℕ} {A : Mat n} {P Q : Submodule ℂ (H n)}
open Module

inductive Strength where
  | strong
  | weak
deriving DecidableEq

def Good : Strength → ℂ → Prop
  | .strong, z => 0 < z
  | .weak, z => 0 ≤ z

def index (s : Strength) (A : Mat n) : ℕ :=
  match s with
  | .strong => (inertia A).1
  | .weak => (inertia A).1 + (inertia A).2.2

theorem strong_count (A : Mat n) :
    index .strong A = (values A).countP (0 < ·) := rfl

theorem weak_count (A : Mat n) :
    index .weak A = (values A).countP (0 ≤ ·) := by
  change (values A).countP (0 < ·) + (values A).countP (· = 0) = _
  induction values A using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rcases lt_trichotomy x 0 with h|h|h
    · simp [h.ne,not_lt.mpr h.le,not_le.mpr h,ih]
    · subst x
      simp [ih,← add_assoc]
    · simp [h,h.ne',h.le]
      omega

variable {s : Strength}

theorem Good.nonneg {z : ℂ} (a : Good s z) : 0 ≤ z := by
  cases s
  · exact le_of_lt a
  exact a

theorem Good.of_pos {z : ℂ} (a : 0 < z) : Good s z := by
  cases s
  · exact a
  exact a.le

def OnPlane (s : Strength) (A : Mat n) (P : Submodule ℂ (H n)) : Prop :=
  ∀ v ∈ P, v ≠ 0 → Good s (h A v v)

theorem OnPlane.mono (e : OnPlane s A P) (b : Q ≤ P) : OnPlane s A Q :=
  fun v j => e v (b j)

theorem OnPlane.weak (e : OnPlane s A P) : OnPlane .weak A P :=
  fun v j t => (e v j t).nonneg

theorem OnPlane.nonneg (e : OnPlane s A P) {v : H n} (j : v ∈ P) : 0 ≤ h A v v := by
  by_cases i : v = 0
  · simp [i,h_matrix]
  exact (e v j i).nonneg

theorem exists_plane (a : A.IsHermitian) (s : Strength) :
    ∃ P : Submodule ℂ (H n), index s A ≤ finrank ℂ P ∧ OnPlane s A P := by
  cases s with
  | strong =>
    obtain ⟨P,_,j,hp,_⟩ := split_positive a
    exact ⟨P,j.ge,hp⟩
  | weak =>
    obtain ⟨_,P,_,_,j,hp⟩ := split_positive a.neg
    rw [negative_count a] at j
    have e := Sylvester.total a
    refine ⟨P,by simp only [index]; omega,?_⟩
    intro v hv _
    have i := hp v hv
    rwa [neg_value,neg_nonpos] at i

theorem OnPlane.bound (e : OnPlane s A P) (a : A.IsHermitian) :
    finrank ℂ P ≤ index s A := by
  cases s with
  | strong =>
    obtain ⟨_,Q,_,_,j,hq⟩ := split_positive a
    have d := dimension_bound (P := P) (A := A) e hq
    simp only [index]
    omega
  | weak =>
    obtain ⟨Q,_,j,hq,_⟩ := split_positive a.neg
    have b : ∀ v ∈ P, h (-A) v v ≤ 0 := by
      intro v hv
      rw [neg_value,neg_nonpos]
      exact e.nonneg hv
    have d := dimension_bound hq b
    rw [j,negative_count a] at d
    have t := Sylvester.total a
    simp only [index]
    omega

theorem plane_iff (a : A.IsHermitian) :
    k ≤ index s A ↔ ∃ P : Submodule ℂ (H n), finrank ℂ P = k ∧ OnPlane s A P := by
  constructor
  · intro i
    obtain ⟨P,p,e⟩ := exists_plane a s
    obtain ⟨Q,j,b⟩ := lower_plane (i.trans p)
    exact ⟨Q,b,e.mono j⟩
  rintro ⟨P,kp,e⟩
  exact kp.ge.trans (e.bound a)

/-- The convention q > n gives zero required directions. -/
def Pass (s : Strength) (q : ℕ) (A : Mat n) : Prop := n + 1 - q ≤ index s A

theorem pass_iff (a : A.IsHermitian) :
    Pass s q A ↔ ∃ P : Submodule ℂ (H n), finrank ℂ P = n + 1 - q ∧ OnPlane s A P :=
  plane_iff a

theorem pass_iff_le (a : A.IsHermitian) :
    Pass s q A ↔ ∃ P : Submodule ℂ (H n), n + 1 ≤ finrank ℂ P + q ∧ OnPlane s A P := by
  constructor
  · intro e
    obtain ⟨P,i,j⟩ := (pass_iff a).mp e
    exact ⟨P,by omega,j⟩
  rintro ⟨P,i,j⟩
  exact (Nat.sub_le_iff_le_add.mpr i).trans (j.bound a)

theorem vacuous (s : Strength) (A : Mat n) (b : n < q) : Pass s q A := by
  unfold Pass
  omega

theorem Pass.mono (j : Pass s q A) (b : q ≤ k) : Pass s k A :=
  (Nat.sub_le_sub_left b _).trans j

theorem Pass.weak (j : Pass s q A) : Pass .weak q A := by
  unfold Pass at *
  cases s <;> simp only [index] at * <;> omega

end ANNS.ChapterIII.QConvexity

