module

public import ANNS.ChapterIII.UedaParameter

/-! # ANNS III.2.204. Connected components and compactness in the quotient distance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
  (e : Class X ℝ ≃ₗ[ℝ] E) {D : ℝ} (hD : Larger e.toLinearMap D)

theorem ball_eq_coset (z : Class X Torus) :
    letI := unitaryMetric A e hD
    Metric.ball z D = coset z := by
  let := unitaryMetric A e hD
  apply Set.ext
  intro x
  rw [Metric.mem_ball,dist_comm]
  change quotientLength e.toLinearMap D (x - z) < D ↔ x - z ∈ Set.range (onClass X turn)
  constructor
  · intro h
    by_contra hz
    rw [quotient_outside _ _ hz] at h
    exact lt_irrefl _ h
  rintro ⟨u,h⟩
  rw [← h,quotient_image]
  exact hD u

theorem compact_closed {Y : Type} [MetricSpace Y] {s : Set Y} (h : IsCompact s) :
    IsClosed s := h.isClosed

theorem component_eq (z : Class X Torus) :
    letI := unitaryMetric A e hD
    connectedComponent z = coset z := by
  let := unitaryMetric A e hD
  have ho : IsOpen (coset z) := by rw [← ball_eq_coset A e hD]; exact Metric.isOpen_ball
  have hc : IsClopen (coset z) := ⟨compact_closed (compact_coset A e hD z),ho⟩
  have h : IsConnected (coset z) := by
    rw [← parameter_range e]
    exact isConnected_range (parameter_continuous A e hD z)
  exact (hc.connectedComponent_subset (mem_coset z)).antisymm
    (h.subset_connectedComponent (mem_coset z))

theorem identity_component :
    letI := unitaryMetric A e hD
    connectedComponent (0 : Class X Torus) = Set.range (onClass X turn) := by
  let := unitaryMetric A e hD
  rw [component_eq A e hD]
  apply Set.ext
  intro x
  change x - 0 ∈ Set.range (onClass X turn) ↔ _
  rw [sub_zero]

include A in
theorem finite_cosets :
    ∃ (P : Type) (_ : Finite P) (f : P → Class X Torus), (⋃ i, coset (f i)) = Set.univ := by
  obtain ⟨P,hP,p,_,_,h⟩ := finite_partition A (0 : Class X ℝ →ₗ[ℝ] ℝ)
  let f (t : P) := if k : ∃ x, p x = t then k.choose else 0
  refine ⟨P,hP,f,Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨p x,?_⟩⟩
  have k : ∃ a, p a = p x := ⟨x,rfl⟩
  obtain ⟨u,hu,_⟩ := h x k.choose k.choose_spec.symm
  dsimp only [f]
  rw [dite_eq_left k]
  exact ⟨u,hu⟩

theorem compact_unitary :
    letI := unitaryMetric A e hD
    CompactSpace (Class X Torus) := by
  let := unitaryMetric A e hD
  obtain ⟨P,_,f,hf⟩ := finite_cosets A
  constructor
  rw [← hf]
  exact isCompact_iUnion (fun i => compact_coset A e hD (f i))

end ANNS.ChapterIII.UedaEstimate.Cech
