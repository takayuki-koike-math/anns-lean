module

public import ANNS.ChapterIII.DifferentialFormJet

/-! # ANNS III.1.9. Vanishing of dω is exactly the symmetry needed by the quadratic coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

theorem cyclic_scale (a : H n → Mat n) (x u v w : H n) :
    cyclic a x (I • u) (I • v) (I • w) = I * cyclic a x u v w := by
  simp only [cyclic,jet_smul,jet_smul₂,jet_smul₃,conj_I]
  apply Complex.ext <;> simp <;> ring

theorem cyclic_recover (a : H n → Mat n) (x u v w : H n) :
    cyclic a x u v w - cyclic a x (I • u) (I • v) w =
      2 * (jet a x u v w - jet a x v u w) := by
  simp only [cyclic,jet_smul,jet_smul₂,jet_smul₃,conj_I]
  apply Complex.ext <;> simp <;> ring

theorem closed_iff_symmetric (ha : Smooth a x) (hr : RealNear a x) :
    extDeriv (form a) x = 0 ↔ SymmetricJet a x := by
  constructor
  · intro hz
    have hs (u v w : H n) : (cyclic a x u v w).im = 0 := by
      have h := dform_value ha hr ![u,v,w]
      rw [hz] at h
      change (0:ℂ) = _ at h
      have hh := congrArg Complex.re h
      simp at hh
      linarith
    have ht (u v w : H n) : cyclic a x u v w = 0 := by
      have h := hs (I • u) (I • v) (I • w)
      rw [cyclic_scale,I_mul_im] at h
      exact Complex.ext h (hs _ _ _)
    intro u v w
    have h := cyclic_recover a x u v w
    rw [ht,ht,sub_zero,eq_comm,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left (by norm_num))
  · intro hs
    apply ContinuousAlternatingMap.ext
    intro v
    rw [dform_value ha hr]
    have h (u v w : H n) : cyclic a x u v w = 0 := by
      rw [cyclic,hs u v w,hs v w u,hs w u v]
      ring
    simp [h]

end ANNS.ChapterIII.NormalCoordinates
