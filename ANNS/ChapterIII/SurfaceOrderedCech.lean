module

public import ANNS.ChapterI.IntegralCechComplexCoefficients
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! # ANNS III.2.141. Integral Čech 2-cocycles on the full nerve, including repeated indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

abbrev C (U : ι → Set X) := Cochain U ℤ
abbrev δ (U : ι → Set X) := coboundary U ℤ
abbrev Z (U : ι → Set X) := ↥(cycles (δ U) 2)

def pair (a : C U 1) (i j : ι) : ℤ :=
  if h : ∃ x,x ∈ U i ∧ x ∈ U j then a ⟨![i,j],by
    obtain ⟨x,hx,hy⟩ := h
    exact ⟨x,by intro t;fin_cases t;exact hx;exact hy⟩⟩ else 0

def value (a : C U 2) (i j k : ι) : ℤ :=
  if h : ∃ x,x ∈ U i ∧ x ∈ U j ∧ x ∈ U k then a ⟨![i,j,k],by
    obtain ⟨x,hx,hy,hz⟩ := h
    exact ⟨x,by intro t;fin_cases t;exact hx;exact hy;exact hz⟩⟩ else 0

theorem pair_eq (a : C U 1) (t : Tuple U 1) :
    pair a (t.val 0) (t.val 1) = a t := by
  obtain ⟨x,hx⟩ := t.property
  rw [pair,dite_eq_left ⟨x,hx 0,hx 1⟩]
  exact congrArg a (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem value_eq (a : C U 2) (t : Tuple U 2) :
    value a (t.val 0) (t.val 1) (t.val 2) = a t := by
  obtain ⟨x,hx⟩ := t.property
  rw [value,dite_eq_left ⟨x,hx 0,hx 1,hx 2⟩]
  exact congrArg a (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem d₁ (a : C U 1) (t : Tuple U 2) :
    δ U 1 a t = pair a (t.val 1) (t.val 2) - pair a (t.val 0) (t.val 2) +
      pair a (t.val 0) (t.val 1) := by
  rw [coboundary_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,pow_zero,
    one_smul,show (-1 : ℤ) ^ (0+1) = -1 by decide,neg_smul,add_zero,show (-1 : ℤ) ^ (0+1+1) = 1 by decide]
  change a (omitIndex U 0 t) + (-a (omitIndex U 1 t) + a (omitIndex U 2 t)) = _
  rw [← pair_eq a (omitIndex U 0 t),← pair_eq a (omitIndex U 1 t),
    ← pair_eq a (omitIndex U 2 t),sub_eq_add_neg,add_assoc]
  rfl

theorem d₂ (a : C U 2) (t : Tuple U 3) :
    δ U 2 a t = value a (t.val 1) (t.val 2) (t.val 3) - value a (t.val 0) (t.val 2) (t.val 3)
      + value a (t.val 0) (t.val 1) (t.val 3) - value a (t.val 0) (t.val 1) (t.val 2) := by
  rw [coboundary_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,pow_zero,
    one_smul,show (-1 : ℤ) ^ (0+1) = -1 by decide,neg_smul,add_zero,show (-1 : ℤ) ^ (0+1+1) = 1 by decide,
    show (-1 : ℤ) ^ (0+1+1+1) = -1 by decide]
  change a (omitIndex U 0 t) + (-a (omitIndex U 1 t) +
    (a (omitIndex U 2 t) + -a (omitIndex U 3 t))) = _
  rw [← value_eq a (omitIndex U 0 t),← value_eq a (omitIndex U 1 t),
    ← value_eq a (omitIndex U 2 t),← value_eq a (omitIndex U 3 t),sub_eq_add_neg,sub_eq_add_neg]
  simp only [add_assoc]
  rfl

theorem relation (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) :
    value a.val j k l - value a.val i k l + value a.val i j l - value a.val i j k = 0 := by
  let t : Tuple U 3 := ⟨![i,j,k,l],x,by
    intro z;fin_cases z;exact hi;exact hj;exact hk;exact hl⟩
  exact (d₂ a.val t).symm.trans (congrFun (LinearMap.mem_ker.mp a.property) t)

end ANNS.ChapterIII.SurfaceDegree