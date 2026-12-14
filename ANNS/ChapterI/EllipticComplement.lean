module

public import ANNS.ChapterI.CompactCoercivity
public import ANNS.ChapterI.HilbertComplex

/-! # The kernel complement estimate of I.8.33

Orthogonality is taken in the ambient Hilbert space, while the controlled
norm is the strong domain norm. The estimate follows from compactness; it
is not a field in a structure or a conclusion supplied by the caller.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped InnerProductSpace

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ambientKernel (j P : V →L[ℂ] H) : Submodule ℂ H := P.ker.map j.toLinearMap

def complement (j P : V →L[ℂ] H) : Submodule ℂ V :=
  (ambientKernel j P)ᗮ.comap j.toLinearMap

theorem complement_closed (j P : V →L[ℂ] H) : IsClosed (complement j P : Set V) :=
  (ambientKernel j P).isClosed_orthogonal.preimage j.continuous

theorem complement_injective (j P : V →L[ℂ] H) (hj : Injective j) :
    Injective (P.comp (complement j P).subtypeL) := by
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro v hv
  have hp : P v.val=0 := hv
  have hm : j v.val ∈ ambientKernel j P := ⟨v.val,hp,rfl⟩
  have ho : j v.val ∈ (ambientKernel j P)ᗮ := v.property
  have hz : j v.val=0 := (inner_self_eq_zero (𝕜 := ℂ)).mp
    (((ambientKernel j P).mem_orthogonal (j v.val)).mp ho (j v.val) hm)
  change v=0
  apply Subtype.ext
  exact hj (hz.trans j.map_zero.symm)

theorem complement_coercive [CompleteSpace V] (j P : V →L[ℂ] H)
    (hj : Injective j) (hc : IsCompactOperator j)
    {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) :
    ∃ D : ℝ,0 < D ∧ ∀ v : V,j v ∈ (ambientKernel j P)ᗮ → ‖v‖ ≤ D*‖P v‖ := by
  let S := complement j P
  let : CompleteSpace S := (complement_closed j P).completeSpace_coe
  have hb : Estimate (j.comp S.subtypeL) (P.comp S.subtypeL) C := by
    intro v
    exact hest v.val
  obtain ⟨D,hD,hd⟩ := coercive_of_compact_injective (j.comp S.subtypeL) (P.comp S.subtypeL)
    (hc.comp_clm S.subtypeL) (complement_injective j P hj) hC hb
  exact ⟨D,hD,fun v hv ↦ hd ⟨v,hv⟩⟩

end ANNS.EllipticEstimate
