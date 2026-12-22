module

public import ANNSUedaBridge.RadiusBaire

/-! # ANNS III.3.11. Exact radii in every neighborhood of the weighted coefficient data. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


theorem exact_near_data (a : Available α t) (hr : 0 < r) (v : r < t)
    {U : Set Data} (o : IsOpen U) (m : data r α ∈ U) :
    ∃ d ∈ space r, d ∈ U ∧ α < d.1 ∧ Exact d.1 r := by
  let W : Set Data := U ∩ Prod.fst ⁻¹' Ioi α
  have w : IsOpen W := o.inter (isOpen_Ioi.preimage continuous_fst)
  obtain ⟨s,b,c⟩ := exists_between v
  obtain ⟨β,l,p,q⟩ := in_neighborhood a hr b c o m
  let z : space r := ⟨data r β,in_space p.1 b⟩
  have y : z ∈ Subtype.val ⁻¹' W := ⟨q,l⟩
  obtain ⟨d,h,j⟩ := dense_iff_inter_open.mp (exact_dense hr) _
    (w.preimage continuous_subtypeVal) ⟨z,y⟩
  exact ⟨d.1,d.property,h.1,h.2,j⟩

theorem approximation (a : Available α t) (hr : 0 < r) (v : r < t)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d ∈ space r, α < d.1 ∧ d.1 < α+ε ∧ Exact d.1 r ∧
      ‖d.2 0 - row α r 0‖ < ε := by
  let F : Data → Row := fun d => d.2 0
  have f : Continuous F := (continuous_apply _).comp continuous_snd
  have p : IsOpen ((Prod.fst ⁻¹' Iio (α+ε)) ∩ F ⁻¹' ball (row α r 0) ε) :=
    (isOpen_Iio.preimage continuous_fst).inter (isOpen_ball.preimage f)
  obtain ⟨d,h,u,l,j⟩ := exact_near_data a hr v p
    ⟨show α < α+ε from lt_add_of_pos_right _ he,mem_ball_self he⟩
  exact ⟨d,h,l,u.1,j,by rw [← dist_eq_norm_sub]; exact u.2⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
