module

public import ANNS.ChapterIII.PerezContactContraction

/-! # ANNS III.3.24. Contractibility from the two exterior coordinates. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

open ContinuousMap

/-- Any sufficiently thin parameter collar lies inside a prescribed open set. -/
def Approaches (K : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  ∀ V : Set ℂ, IsOpen V → K ⊆ V → ∃ s : ℝ, 1 < s ∧ domain K e s ⊆ V

variable {e : OpenPartialHomeomorph ℂ ℂ}

/-- Move the e-collar into a thinner h-collar. Truncation in the global h-coordinate
then extends the terminal map through the contractible plane. -/
theorem Param.contractible (a : Param K e R) (b : Approaches K e) (k : IsCompact K)
    (ex : Exterior K h) : ContractibleSpace (domain K e R) := by
  obtain ⟨r,hr,t⟩ := exterior_domains ex (a.open_domain a.radius le_rfl) subset_union_left
  obtain ⟨s,hs,sr⟩ := exists_between hr
  have j := exterior_param ex k hs
  obtain ⟨δ,u,v⟩ := b _ (j.open_domain hs le_rfl) subset_union_left
  let F : C(ℂ,domain K e R) :=
    ⟨fun z => ⟨trim K h s z,t (global_into ex k hs sr z)⟩,
      (global_cont ex k hs).subtype_mk _⟩
  exact contractible_of_fixed a k.isClosed u F
    (fun _ hx => trim_id j le_rfl le_rfl (v hx))

theorem Param.simply_connected (a : Param K e R) (b : Approaches K e) (k : IsCompact K)
    (ex : Exterior K h) : IsSimplyConnected (domain K e R) := by
  let := a.contractible b k ex
  exact SimplyConnectedSpace.ofContractible (domain K e R)

theorem Param.larger (a : Param K e R) : K ⊂ domain K e R := by
  obtain ⟨s,u,v⟩ := exists_between a.radius
  have w : (s:ℂ) ∈ ringSet R := by
    have m : ‖(s:ℂ)‖ = s := by
      rw [Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans u).le]
    exact ⟨m.symm ▸ u,m.symm ▸ v⟩
  exact ⟨subset_union_left,fun l => a.avoids _ w (l (Or.inr (mem_image_of_mem _ w)))⟩

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
