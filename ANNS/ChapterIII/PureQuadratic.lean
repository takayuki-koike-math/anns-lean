module

public import ANNS.ChapterIII.ComplexHyperplane

/-! # ANNS III.1.14. The pure holomorphic part of an arbitrary quadratic form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

abbrev RealBilin (n : ℕ) := H n →L[ℝ] H n →L[ℝ] ℝ
abbrev ComplexBilin (n : ℕ) := H n →L[ℂ] H n →L[ℂ] ℂ

def polar (S : RealBilin n) (u : H n) : H n →L[ℝ] ℂ :=
  ofRealCLM.comp (S u) - I • ofRealCLM.comp (S (I • u))

def pureRow (S : RealBilin n) (u : H n) : H n →L[ℂ] ℂ :=
  (complexDifferential (polar S u) 0).toContinuousLinearMap

theorem pureRow_apply (S : RealBilin n) (u v : H n) :
    pureRow S u v = (((S u v : ℂ) - I * S (I • u) v) -
      I * ((S u (I • v) : ℂ) - I * S (I • u) (I • v))) / 2 := by
  change D (polar S u) 0 v = _
  rw [D,(polar S u).fderiv]
  rfl

theorem pureRow_flip (S : RealBilin n) (u v : H n) :
    pureRow S u v = pureRow S.flip v u := by
  rw [pureRow_apply,pureRow_apply]
  simp only [ContinuousLinearMap.flip_apply]
  ring

def purePart (S : RealBilin n) : ComplexBilin n :=
  LinearMap.toContinuousLinearMap
    { toFun := pureRow S
      map_add' := by
        intro u w
        apply ContinuousLinearMap.ext
        intro v
        simp only [add_apply,pureRow_flip S _ v,map_add]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro v
        simp only [RingHom.id_apply,smul_apply,pureRow_flip S _ v,map_smul] }

theorem purePart_real (S : RealBilin n) (u v : H n) :
    (purePart S u v).re = (S u v - S (I • u) (I • v)) / 2 := by
  change (pureRow S u v).re = _
  rw [pureRow_apply]
  simp [div_eq_mul_inv]

theorem purePart_symm {S : RealBilin n} (hs : ∀ u v, S u v = S v u) :
    ∀ u v, purePart S u v = purePart S v u := by
  have he : S.flip = S := ContinuousLinearMap.ext fun u ↦
    ContinuousLinearMap.ext fun v ↦ hs v u
  intro u v
  exact (pureRow_flip S u v).trans (by rw [he];rfl)

end ANNS.ChapterIII.Hypersurface
