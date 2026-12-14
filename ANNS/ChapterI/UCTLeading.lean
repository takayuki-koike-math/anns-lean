module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.SetTheory.Cardinal.Basic

/-! # Leading coefficients of a submodule over a PID, arbitrary rank
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function
open scoped TensorProduct
universe u v w

namespace ANNS.PIDSubmodule

open Module Submodule.IsPrincipal
variable {R B ι : Type*} [CommRing R] [IsPrincipalIdealRing R]
  [AddCommGroup B] [Module R B] [LinearOrder ι] (b : Basis ι R B) (P : Submodule R B)

def coord (i : ι) : P →ₗ[R] R := (b.coord i).comp P.subtype

def through (i : ι) : Submodule R P where
  carrier := {x | ∀ j, i < j → coord b P j x = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := by
    intro x y hx hy j hj
    rw [map_add,hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro r x hx j hj
    rw [map_smul,hx j hj,smul_zero]

def coeffIdeal (i : ι) : Ideal R := (through b P i).map (coord b P i)

theorem leading_exists (i : ι) :
    ∃ x ∈ through b P i, coord b P i x = generator (coeffIdeal b P i) :=
  generator_mem (coeffIdeal b P i)

def lead (i : ι) : P := (leading_exists b P i).choose
theorem through_lead (i : ι) : lead b P i ∈ through b P i :=
  (leading_exists b P i).choose_spec.1
theorem coord_lead (i : ι) : coord b P i (lead b P i) = generator (coeffIdeal b P i) :=
  (leading_exists b P i).choose_spec.2

abbrev Pivots := {i : ι // coord b P i (lead b P i) ≠ 0}
def col (a : Pivots b P) := lead b P a.val

variable [IsDomain R]

theorem independent : LinearIndependent R (col b P) := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro g hg
    rw [Finset.sum_insert (fun h ↦ (lt_irrefl a) (ha a h))] at hg
    have h0 : coord b P a.val (∑ i ∈ s,g i • col b P i) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hz : coord b P a.val (col b P i) = 0 :=
        through_lead b P i.val a.val (ha i hi)
      rw [map_smul,hz,smul_zero]
    have h := congrArg (coord b P a.val) hg
    rw [map_add,h0,add_zero,map_zero,map_smul,smul_eq_mul] at h
    have hn : g a = 0 := (mul_eq_zero.mp h).resolve_right a.property
    rw [hn,zero_smul,zero_add] at hg
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h'
    · exact hn
    · exact ih g hg i h'

end ANNS.PIDSubmodule
