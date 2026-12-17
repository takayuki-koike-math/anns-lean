module

public import ANNS.ChapterIII.ComplexTangent

/-! # ANNS III.1.1. The two inverse maps and the Wirtinger frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.ComplexTangent

open Complex
open scoped ComplexConjugate Classical

variable {n : ℕ}

theorem lift10_eq (v : H n) : lift10 v = realIn v - I • J n (realIn v) := by
  rw [J_realIn]
  ext j <;> apply Complex.ext <;> simp [realIn,lift10]

theorem realIn_inv (w : T10 n) :
    realIn ((to10 n).symm w) = (1/2 : ℂ) • (w.val + bar w.val) := by
  change realIn w.val.1 = _
  ext j <;> apply Complex.ext <;> simp [realIn,bar,mem_T10.mp w.property] <;> ring

theorem bar_lift10 (v : H n) : bar (lift10 v) = lift01 (conj v) := by
  ext j <;> simp [bar,lift10,lift01]

theorem realIn_T10 {v : H n} : realIn v ∈ T10 n ↔ v = 0 := by
  rw [mem_T10]
  constructor
  · intro h
    ext i
    apply Complex.ext
    · simpa [realIn] using congrArg Complex.im (congrFun h i)
    · simpa [realIn] using congrArg Complex.re (congrFun h i)
  · rintro rfl
    ext i; apply Complex.ext <;> simp [realIn]

theorem remark_1_1 (n : ℕ) :
    ∃ e : H n ≃L[ℂ] T10 n, (∀ v, (e v).val = realIn v - I • J n (realIn v)) ∧
      (∀ w, realIn (e.symm w) = (1/2 : ℂ) • (w.val + bar w.val)) ∧
      ∀ v, realIn v ∈ T10 n ↔ v = 0 :=
  ⟨to10 n,lift10_eq,realIn_inv,fun _ ↦ realIn_T10⟩

def dz (w : TC n) : H n := w.1 + I • w.2
def dzBar (w : TC n) : H n := w.1 - I • w.2

def partialZ (v : H n) : TC n := (1/2:ℂ) • lift10 v
def partialBar (v : H n) : TC n := (1/2:ℂ) • lift01 v

@[simp] theorem dz_partialZ (v : H n) : dz (partialZ v) = v := by
  ext i; apply Complex.ext <;> simp [dz,partialZ,lift10] <;> ring

@[simp] theorem dzBar_partialZ (v : H n) : dzBar (partialZ v) = 0 := by
  ext i; apply Complex.ext <;> simp [dzBar,partialZ,lift10]

@[simp] theorem dz_partialBar (v : H n) : dz (partialBar v) = 0 := by
  ext i; apply Complex.ext <;> simp [dz,partialBar,lift01]

@[simp] theorem dzBar_partialBar (v : H n) : dzBar (partialBar v) = v := by
  ext i; apply Complex.ext <;> simp [dzBar,partialBar,lift01] <;> ring

@[simp] theorem dz_realIn (v : H n) : dz (realIn v) = v := by
  ext i; apply Complex.ext <;> simp [dz,realIn]

@[simp] theorem dzBar_realIn (v : H n) : dzBar (realIn v) = conj v := by
  ext i; apply Complex.ext <;> simp [dzBar,realIn]

theorem decomposition (w : TC n) :
    partialZ (dz w) + partialBar (dzBar w) = w := by
  ext i <;> apply Complex.ext <;> simp [partialZ,partialBar,lift10,lift01,dz,dzBar] <;> ring

theorem formula_91 (n : ℕ) : IsCompl (T10 n) (T01 n) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro w hw hk
    have h : w.1 = 0 := by
      have he := (mem_T10.mp hw).symm.trans (mem_T01.mp hk)
      ext j
      apply Complex.ext
      · have := congrArg Complex.im (congrFun he j)
        simp at this ⊢
        linarith
      · have := congrArg Complex.re (congrFun he j)
        simp at this ⊢
        linarith
    exact Prod.ext h (by rw [mem_T01.mp hk,h,smul_zero];rfl)
  · rw [codisjoint_iff,eq_top_iff]
    intro w _
    exact Submodule.mem_sup.mpr ⟨_,(T10 n).smul_mem (1/2:ℂ)
      (show lift10 (dz w) ∈ T10 n from mem_T10.mpr rfl),_,(T01 n).smul_mem (1/2:ℂ)
      (show lift01 (dzBar w) ∈ T01 n from mem_T01.mpr rfl),decomposition w⟩

end ANNS.ChapterIII.ComplexTangent
