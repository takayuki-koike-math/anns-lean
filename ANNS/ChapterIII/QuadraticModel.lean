module

public import ANNS.ChapterIII.LastCoordinate
public import ANNS.ChapterIII.SecondChain

/-! # ANNS III.1.14. The quadratic contribution of the tangential Levi form -/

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

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open Jet

/-- The quadratic term in (103). -/
def model (r : Fin m → ℝ) (u : Base m) : ℝ := ∑ i, r i * ‖u.1 i‖ ^ 2

theorem model_diag (r : Fin m → ℝ) (u : Base m) :
    (model r u:ℂ) = h (diagonal fun i ↦ (r i:ℂ)) u.1 u.1 := by
  rw [model,h_matrix,Complex.ofReal_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofReal_mul,mulVec_diagonal,Pi.star_apply,star_def,
    show (↑(‖u.1 i‖ ^ 2) : ℂ) = u.1 i * conj (u.1 i) by
      rw [mul_comm,Complex.conj_mul',Complex.ofReal_pow]]
  ring

theorem second_real {n : ℕ} {f : H n → ℝ} {p : H n} (hf : ContDiffAt ℝ 2 f p) (u v : H n) :
    second (lift f) p u v = (↑(sndD f p u v) : ℂ) :=
  sndD_linear_comp ofRealCLM hf u v

theorem form_real_diag {n : ℕ} {f : H n → ℝ} {p : H n}
    (hf : ContDiffAt ℝ 2 f p) (v : H n) :
    form f p v v = (↑((sndD f p v v + sndD f p (I • v) (I • v))/4) : ℂ) := by
  rw [form,levi_diag (smooth_lift hf),second_real hf,second_real hf]
  push_cast
  rfl

namespace Adapted

variable (A : Adapted ρ x r)

theorem tangent_value (hr : ContDiffAt ℝ 2 ρ x) (u : Base m) :
    (model r u:ℂ) = form ρ x (A.tang u.1) (A.tang u.1) := by
  rw [model_diag,← A.diag,gram_pull hr,h_pull,form,levi_matrix (smooth_lift hr)]
  rfl

theorem model_real (hr : ContDiffAt ℝ 2 ρ x) (u : Base m) :
    model r u = (sndD ρ x (A.tang u.1) (A.tang u.1) +
      sndD ρ x (I • A.tang u.1) (I • A.tang u.1))/4 := by
  apply ofReal_injective
  rw [A.tangent_value hr,form_real_diag hr]

end Adapted

end ANNS.ChapterIII.Hypersurface
