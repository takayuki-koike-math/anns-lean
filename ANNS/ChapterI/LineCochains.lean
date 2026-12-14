module

public import ANNS.ChapterI.LineChange
public import ANNS.ChapterI.IntegralCechComplexCoefficients

/-! # Integral cochains on nonempty intersections, with all repeated indices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
open CechCochains Integral.NonnegativeCohomology
variable {P : Good X ι}

def readAt {n : ℕ} (c : Cochain P.U ℤ n) (v : Fin (n+1) → ι) : ℤ :=
  if h : ∃ x,∀ i,x ∈ P.U (v i) then c ⟨v,h⟩ else 0

theorem readAt_eq {n : ℕ} (c : Cochain P.U ℤ n) (t : Tuple P.U n)
    (v : Fin (n+1) → ι) (e : v = t.1) : readAt c v = c t := by
  subst v
  rw [readAt,dite_eq_left t.2]
  rfl

def pairAt (m : Cochain P.U ℤ 1) (i j : ι) := readAt m ![i,j]
def tripleAt (c : Cochain P.U ℤ 2) (i j k : ι) := readAt c ![i,j,k]

theorem pairAt_tuple (m : Cochain P.U ℤ 1) (t : Tuple P.U 1) :
    pairAt m (t.1 0) (t.1 1) = m t := by
  apply readAt_eq
  funext i
  fin_cases i <;> rfl

theorem tripleAt_tuple (c : Cochain P.U ℤ 2) (t : Tuple P.U 2) :
    tripleAt c (t.1 0) (t.1 1) (t.1 2) = c t := by
  apply readAt_eq
  funext i
  fin_cases i <;> rfl

def mkPair (P : Good X ι) (m : ι → ι → ℤ) : Cochain P.U ℤ 1 :=
  fun t ↦ m (t.1 0) (t.1 1)
def mkTriple (P : Good X ι) (n : ι → ι → ι → ℤ) : Cochain P.U ℤ 2 :=
  fun t ↦ n (t.1 0) (t.1 1) (t.1 2)

theorem pairAt_mk (m : ι → ι → ℤ) {i j : ι} {x : X} (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    pairAt (mkPair P m) i j = m i j := by
  have h : ∃ y,∀ a : Fin 2,y ∈ P.U (![i,j] a) :=
    ⟨x,by intro a;fin_cases a;exact hi;exact hj⟩
  rw [pairAt,readAt,dite_eq_left h]
  rfl

theorem tripleAt_mk (n : ι → ι → ι → ℤ) {i j k : ι} {x : X}
    (hi : x ∈ P.U i) (hj : x ∈ P.U j) (hk : x ∈ P.U k) :
    tripleAt (mkTriple P n) i j k = n i j k := by
  have h : ∃ y,∀ a : Fin 3,y ∈ P.U (![i,j,k] a) :=
    ⟨x,by intro a;fin_cases a;exact hi;exact hj;exact hk⟩
  rw [tripleAt,readAt,dite_eq_left h]
  rfl

theorem delta_one (m : Cochain P.U ℤ 1) (t : Tuple P.U 2) :
    coboundary P.U ℤ 1 m t =
    pairAt m (t.1 1) (t.1 2) - pairAt m (t.1 0) (t.1 2) + pairAt m (t.1 0) (t.1 1) := by
  rw [coboundary_apply]
  change (∑ i : Fin 3,(-1 : ℤ)^i.val • m (omitIndex P.U i t)) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [← pairAt_tuple m,Fin.val_succ,Fin.val_zero,zero_add,pow_zero,one_smul,
    pow_one,neg_smul,show (-1 : ℤ)^(1+1) = 1 by decide]
  rw [← add_assoc,← sub_eq_add_neg]
  rfl

theorem delta_two (c : Cochain P.U ℤ 2) (t : Tuple P.U 3) :
    coboundary P.U ℤ 2 c t = tripleAt c (t.1 1) (t.1 2) (t.1 3) -
      tripleAt c (t.1 0) (t.1 2) (t.1 3) + tripleAt c (t.1 0) (t.1 1) (t.1 3) -
      tripleAt c (t.1 0) (t.1 1) (t.1 2) := by
  rw [coboundary_apply]
  change (∑ i : Fin 4,(-1 : ℤ)^i.val • c (omitIndex P.U i t)) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [← tripleAt_tuple c,Fin.val_succ,Fin.val_zero,zero_add,pow_zero,one_smul,
    pow_one,neg_smul,show (-1 : ℤ)^(1+1) = 1 by decide,show (-1 : ℤ)^3 = -1 by decide]
  rw [← add_assoc,← add_assoc,← sub_eq_add_neg,← sub_eq_add_neg]
  rfl

end ANNS.LineClass
