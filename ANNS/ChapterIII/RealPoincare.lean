module

public import ANNS.ChapterIII.RadialHomotopy
public import ANNS.ChapterIII.WedgeAdjoint

/-! # ANNS III.2.22. The Poincaré lemma for real forms in complex coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

open MeasureTheory
variable {b : H n} (h : StarConvex ℝ b (U : Set (H n)))

theorem cbar_total {v : Local U} (hv : v ∈ totalDegree U k) :
    cbar U v ∈ totalDegree U k := by
  induction hv using Submodule.span_induction with
  | mem _ h₀ =>
    obtain ⟨p,q,hpq,h₀⟩ := h₀
    exact total_mem (cbar_degree h₀) ((Nat.add_comm q p).trans hpq)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h₀ => rw [cbar_smul]; exact Submodule.smul_mem _ _ h₀

include h in
theorem real_poincare {v : Local U} (hv : v ∈ totalDegree U (k+1))
    (hr : cbar U v = v) (hd : d (direction U) v = 0) :
    ∃ w ∈ totalDegree U k, cbar U w = w ∧ d (direction U) w = v := by
  let u := homotopy h k v
  have hu : u ∈ totalDegree U k := homotopy_total h hv
  have he : d (direction U) u = v := primitive h hv hd
  refine ⟨(2 : ℂ)⁻¹ • (u + cbar U u),
    Submodule.smul_mem _ _ (Submodule.add_mem _ hu (cbar_total hu)),?_,?_⟩
  · rw [cbar_smul,map_add,cbar_twice,map_inv₀,map_ofNat,add_comm u]
  · rw [map_smul,map_add,← cbar_d,he,hr,← two_smul ℂ v,inv_smul_smul₀ (by norm_num)]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
