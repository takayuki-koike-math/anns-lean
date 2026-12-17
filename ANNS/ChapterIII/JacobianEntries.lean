module

public import ANNS.ChapterIII.AnalyticSubstitution

/-! # ANNS III.1, (125). The pulled back generators are closed in both directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

namespace Substitution

def coordinate (h : Substitution F U V) (i : Fin m) : Scalar U :=
  ofSmooth (fun y ↦ F y i) (contDiffOn_pi.mp h.smooth i)

theorem coordinate_eq (h : Substitution F U V) (hx : x ∈ U) (i : Fin m) :
    (h.coordinate i).val =ᶠ[𝓝 x] (fun y ↦ F y i) := ofSmooth_eq _ _ hx

def named (h : Substitution F U V) (i : Fin m) : Side → Scalar U
  | .hol => h.coordinate i
  | .anti => barScalar U (h.coordinate i)

def entry (h : Substitution F U V) (t : Side) (i : Fin m) (j : Fin n) : Scalar U :=
  partialOp (direction U) t j (h.named i t)

theorem diff_coordinate (h : Substitution F U V) (hx : x ∈ U) (i : Fin m) :
    DifferentiableAt ℂ (h.coordinate i).val x :=
  (differentiableAt_pi.mp (h.analytic x hx).differentiableAt i).congr_of_eventuallyEq
    (h.coordinate_eq hx i)

theorem hol_coordinate (h : Substitution F U V) (hx : x ∈ U) (i : Fin m) (j : Fin n) :
    D (h.coordinate i).val x (e j) = hol F x i j := by
  have hf := (h.analytic x hx).differentiableAt
  rw [D_congr (h.coordinate_eq hx i),D_holomorphic (differentiableAt_pi.mp hf i),
    hol_coord hf]
  rfl

theorem entry_apply (h : Substitution F U V) (hx : x ∈ U) (t : Side) (i : Fin m) (j : Fin n) :
    (h.entry t i j).val x = block (hol F x) t i j := by
  cases t with
  | hol =>
    rw [entry,partial_hol _ _ hx]
    exact h.hol_coordinate hx i j
  | anti =>
    rw [entry,partial_anti _ _ hx]
    change Db (fun y ↦ conj ((h.coordinate i).val y)) x (e j) = _
    rw [Db_conj (scalar_diff _ hx),h.hol_coordinate hx i j]
    rfl

theorem cross (h : Substitution F U V) (i : Fin m) {s t : Side} (ht : s ≠ t) (j : Fin n) :
    partialOp (direction U) s j (h.named i t) = 0 := by
  apply scalar_ext
  intro y hy
  cases s <;> cases t
  · exact (ht rfl).elim
  · rw [partial_hol _ _ hy]
    change D (fun z ↦ conj ((h.coordinate i).val z)) y (e j) = 0
    rw [D_conj (scalar_diff _ hy),Db_holomorphic (h.diff_coordinate hy i),map_zero]
  · rw [partial_anti _ _ hy]
    exact Db_holomorphic (h.diff_coordinate hy i) _
  · exact (ht rfl).elim

theorem entry_closed (h : Substitution F U V) (t s : Side) (i : Fin m) (j k : Fin n) :
    partialOp (direction U) s k (h.entry t i j) =
      if s = t then partialOp (direction U) t j (h.entry t i k) else 0 := by
  rw [entry,partial_comm (direction_comm U)]
  split
  · next he => subst s; rfl
  · next he => rw [h.cross i he,map_zero]

end Substitution
end ANNS.ChapterIII.Bidegree
