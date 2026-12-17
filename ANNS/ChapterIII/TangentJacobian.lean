module

public import ANNS.ChapterIII.ComplexifiedJacobian

/-! # ANNS III.1, p.366. The type decomposition of the differential -/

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

theorem complexified_z (F : H n → H m) (x v : H n) :
    complexified F x (partialZ v) =
      partialZ (zPart F x *ᵥ v) + partialBar ((barPart F x).map conj *ᵥ v) := by
  simp [complexified]

theorem complexified_bar (F : H n → H m) (x v : H n) :
    complexified F x (partialBar v) =
      partialZ (barPart F x *ᵥ v) + partialBar ((zPart F x).map conj *ᵥ v) := by
  simp [complexified]

theorem complexified_hol_z (hf : DifferentiableAt ℂ F x) (v : H n) :
    complexified F x (partialZ v) = partialZ (fderiv ℂ F x v) := by
  rw [complexified_z,zPart_hol hf,barPart_hol hf,hol_mulVec]
  have he : (0 : Matrix (Fin m) (Fin n) ℂ).map conj = 0 := by ext; simp
  simp [he,partialBar,lift01]

theorem complexified_hol_bar (hf : DifferentiableAt ℂ F x) (v : H n) :
    complexified F x (partialBar v) = partialBar (conj (fderiv ℂ F x (conj v))) := by
  rw [complexified_bar,barPart_hol hf,zPart_hol hf]
  have he : (hol F x).map conj *ᵥ v = conj (fderiv ℂ F x (conj v)) := by
    rw [← hol_mulVec]
    ext; simp [mulVec,dotProduct]
  simp [he,partialZ,lift10]

theorem in_z {v : TC n} (hv : v ∈ T10 n) :
    v = partialZ (dz v) := by
  have h : dzBar v = 0 := by
    rw [dzBar,mem_T10.mp hv,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,sub_self]
  have hd := decomposition v
  rw [h,show partialBar (0 : H n) = 0 by simp [partialBar,lift01],add_zero] at hd
  exact hd.symm

theorem in_bar {v : TC n} (hv : v ∈ T01 n) :
    v = partialBar (dzBar v) := by
  have h : dz v = 0 := by
    rw [dz,mem_T01.mp hv,smul_smul,I_mul_I,neg_one_smul,add_neg_cancel]
  have hd := decomposition v
  rw [h,show partialZ (0 : H n) = 0 by simp [partialZ,lift10],zero_add] at hd
  exact hd.symm

theorem preserves_types (hf : DifferentiableAt ℂ F x) :
    MapsTo (complexified F x) (T10 n) (T10 m) ∧ MapsTo (complexified F x) (T01 n) (T01 m) := by
  constructor
  · intro v hv
    rw [in_z hv,complexified_hol_z hf]
    exact (T10 m).smul_mem _ (mem_T10.mpr rfl)
  · intro v hv
    rw [in_bar hv,complexified_hol_bar hf]
    exact (T01 m).smul_mem _ (mem_T01.mpr rfl)

end ANNS.ChapterIII.Jacobian
