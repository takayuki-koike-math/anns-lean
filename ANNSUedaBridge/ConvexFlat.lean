module

public import ANNSUedaBridge.ConvexNeighborhood

/-! # ANNS V.3.6. The cofinal system for a flat defining system. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)


open ANNS.ChapterIV.SmoothCurve

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {A : System Z J W}

def modulus (A : System Z J W) (x : X) : ℝ :=
  if h : ∃ i, x ∈ A.domain i then ‖A.coord h.choose x‖ else 0

theorem modulus_eq (ha : A.Linear) {i : J} (hx : x ∈ A.domain i) :
    modulus A x = ‖A.coord i x‖ := by
  have he : ∃ j, x ∈ A.domain j := ⟨i,hx⟩
  rw [modulus,dite_eq_left he,ha _ i _ ⟨he.choose_spec,hx⟩,norm_mul,
    A.unit_norm _ _ _ ⟨he.choose_spec,hx⟩,one_mul]

theorem of_linear [T2Space X] (hc : IsCompact Z) (ha : A.Linear) : Basis (ℂ × ℂ) Z := by
  let _ := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  refine basis_of_modulus (u := modulus A) Arc.pair.symm hc
    (isOpen_iUnion A.isOpen) A.covers ?_ ?_ ?_
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers hx)
    rw [modulus_eq ha hi,(A.zero_iff i x hi).mpr hx,norm_zero]
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
    rw [modulus_eq ha hi]
    exact norm_pos_iff.mpr ((A.zero_iff i x hi).not.mpr hx.2)
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨A.coord i,?_⟩
  filter_upwards [(A.isOpen i).mem_nhds hi] with y hy
  exact ⟨(A.holomorphic i).contMDiffAt ((A.isOpen i).mem_nhds hy),modulus_eq ha hy⟩

theorem of_flat [T2Space X] (hc : IsCompact Z)
    (h : Ueda.Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X Z) : Basis (ℂ × ℂ) Z := by
  obtain ⟨_,_,_,⟨B⟩⟩ := h
  exact of_linear hc (ofFlat_linear B)

end
end ANNS.ChapterV.Pseudoconvexity
