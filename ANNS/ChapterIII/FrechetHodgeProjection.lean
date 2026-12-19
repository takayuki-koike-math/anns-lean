module

public import ANNS.ChapterIII.FrechetHodgeEnergy

/-! # ANNS III.2.120. Orthogonal projection to the L² closure of the smooth cycles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096

variable (C : ComplexData) (q : ℕ)

theorem test_ext {u v : Hilb C q} (h : ∀ t, ⟪u,j C q t⟫_ℂ = ⟪v,j C q t⟫_ℂ) :
    u = v := by
  have he := (C.stage q).dense.equalizer (innerSL ℂ u).continuous (innerSL ℂ v).continuous
    (funext h)
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left,sub_eq_zero]
  exact congrFun he _

def closedCycles : Submodule ℂ (Hilb C q) :=
  ((C.d q).ker.map (j C q).toLinearMap).topologicalClosure

instance : CompleteSpace (closedCycles C q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def project := (closedCycles C q).starProjection

theorem in_closure {u : F C q} (hu : C.d q u = 0) : j C q u ∈ closedCycles C q :=
  subset_closure (show j C q u ∈ (C.d q).ker.map (j C q).toLinearMap from ⟨u,hu,rfl⟩)

theorem orthogonal_b (y : F C (q+1)) :
    j C q (C.b q y) ∈ (closedCycles C q)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hc : IsClosed {x : Hilb C q | ⟪x,j C q (C.b q y)⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal (s := ((C.d q).ker.map (j C q).toLinearMap : Set (Hilb C q))) ?_ hc hx
  rintro _ ⟨u,hu,rfl⟩
  change ⟪j C q u,j C q (C.b q y)⟫_ℂ = 0
  rw [← C.adjoint,show C.d q u = 0 from hu,map_zero,inner_zero_left]

theorem orthogonal_cycle (v : Hilb C q) {u : F C q} (hu : C.d q u = 0) :
    ⟪project C q v,j C q u⟫_ℂ = ⟪v,j C q u⟫_ℂ := by
  have he := ((closedCycles C q).mem_orthogonal' _).mp
    ((closedCycles C q).sub_starProjection_mem_orthogonal v) _ (in_closure C q hu)
  rw [inner_sub_left,sub_eq_zero] at he
  exact he.symm

end ANNS.ChapterIII.FrechetHodge
