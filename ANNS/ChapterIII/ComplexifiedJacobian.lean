module

public import ANNS.ChapterIII.ChainCoordinates

/-! # ANNS III.1, p.366. Complexification of a real-linear differential in the two frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Jacobian

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n m k : ℕ} {F : H n → H m} {G : H m → H k} {g : H m → ℂ} {x : H n}

def zPart (F : H n → H m) (x : H n) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j ↦ D (fun y ↦ F y i) x (e j)

def barPart (F : H n → H m) (x : H n) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j ↦ Db (fun y ↦ F y i) x (e j)

theorem zPart_hol (hF : DifferentiableAt ℂ F x) : zPart F x = hol F x := by
  ext i j
  exact (D_holomorphic (differentiableAt_pi.mp hF i) (e j)).trans (hol_coord hF i j).symm

theorem barPart_hol (hF : DifferentiableAt ℂ F x) : barPart F x = 0 := by
  ext i j
  exact Db_holomorphic (differentiableAt_pi.mp hF i) _

theorem real_parts (hF : DifferentiableAt ℝ F x) (v : H n) :
    fderiv ℝ F x v = zPart F x *ᵥ v + barPart F x *ᵥ conj v := by
  ext i
  have h := expansion (differentiableAt_pi.mp hF i) v
  rw [fderiv_apply hF i,Finset.sum_add_distrib] at h
  exact h

theorem real_parts_conj (hF : DifferentiableAt ℝ F x) (v : H n) :
    conj (fderiv ℝ F x v) = (barPart F x).map conj *ᵥ v +
      (zPart F x).map conj *ᵥ conj v := by
  rw [real_parts hF]
  ext i
  simp [mulVec,dotProduct,add_comm]

theorem dz_add (u v : TC n) : dz (u+v) = dz u + dz v := by
  simp [dz,smul_add,add_add_add_comm]
theorem dzBar_add (u v : TC n) : dzBar (u+v) = dzBar u + dzBar v := by
  simp [dzBar,smul_add,sub_eq_add_neg,add_add_add_comm,add_comm]

theorem partial_add (u v : H n) : partialZ (u+v) = partialZ u + partialZ v := by
  ext j <;> simp [partialZ,lift10]
theorem partialBar_add (u v : H n) : partialBar (u+v) = partialBar u + partialBar v := by
  ext j <;> simp [partialBar,lift01]

theorem partial_smul (a : ℂ) (u : H n) : partialZ (a • u) = a • partialZ u := by
  ext j <;> simp [partialZ,lift10,mul_left_comm]
theorem partialBar_smul (a : ℂ) (u : H n) : partialBar (a • u) = a • partialBar u := by
  ext j <;> simp [partialBar,lift01,mul_left_comm]

def complexified (F : H n → H m) (x : H n) : TC n →ₗ[ℂ] TC m where
  toFun t := partialZ (zPart F x *ᵥ dz t + barPart F x *ᵥ dzBar t) +
    partialBar ((barPart F x).map conj *ᵥ dz t + (zPart F x).map conj *ᵥ dzBar t)
  map_add' u v := by
    simp only [dz_add,dzBar_add,mulVec_add,partial_add,partialBar_add]
    abel
  map_smul' a u := by
    have h : dz (a • u) = a • dz u := by
      simp [dz,smul_add,smul_comm I a]
    have k : dzBar (a • u) = a • dzBar u := by
      simp [dzBar,smul_sub,smul_comm I a]
    simp only [h,k,mulVec_smul,← smul_add,partial_smul,partialBar_smul,RingHom.id_apply]

theorem complexified_real (hF : DifferentiableAt ℝ F x) (v : H n) :
    complexified F x (realIn v) = realIn (fderiv ℝ F x v) := by
  have h := decomposition (realIn (fderiv ℝ F x v))
  simp only [dz_realIn,dzBar_realIn] at h
  simp only [complexified,LinearMap.coe_mk,AddHom.coe_mk,dz_realIn,dzBar_realIn,
    ← real_parts hF,← real_parts_conj hF]
  exact h

end ANNS.ChapterIII.Jacobian
