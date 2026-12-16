module

public import Oka.CutSpaces

/-! A complete invariant metric on a metrizable uniform additive group. Taking the supremum over translates preserves the given uniformity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric
variable {E : Type} [AddCommGroup E] [d : MetricSpace E]


def invDist (x y : E) := ⨆ a : E, min 1 (dist (a+x) (a+y))

theorem translated (a x y : E) : min 1 (dist (a+x) (a+y)) ≤ invDist x y :=
  le_ciSup (f := fun u : E => min 1 (dist (u+x) (u+y)))
    ⟨1,by rintro _ ⟨u,rfl⟩; exact min_le_left _ _⟩ a

theorem inv_lower (x y : E) : min 1 (dist x y) ≤ invDist x y := by
  simpa only [zero_add] using translated 0 x y

theorem inv_translation (x y z : E) : invDist (z+x) (z+y) = invDist x y := by
  apply le_antisymm
  · apply ciSup_le
    intro a
    simp only [← add_assoc]
    exact translated _ _ _
  · apply ciSup_le
    intro a
    simpa only [← add_assoc,sub_add_cancel] using translated (a-z) (z+x) (z+y)

theorem inv_triangle (x y z : E) : invDist x z ≤ invDist x y + invDist y z := by
  apply ciSup_le
  intro a
  apply le_trans _ (add_le_add (translated a x y) (translated a y z))
  have e := dist_triangle (a+x) (a+y) (a+z)
  have h1 := dist_nonneg (x := a+x) (y := a+y)
  have h2 := dist_nonneg (x := a+y) (y := a+z)
  simp only [min_def]
  split_ifs <;> linarith

theorem inv_small {δ : ℝ} (_hδ : 0 < δ) {x y : E} (h : invDist x y < min 1 δ) :
    dist x y < δ :=
  lt_of_not_ge fun e => (not_le_of_gt h) ((min_le_min le_rfl e).trans (inv_lower x y))

variable [IsUniformAddGroup E]

theorem inv_control {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ {x y : E}, dist x y < δ → invDist x y < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_add (α := E)) _ (half_pos he)
  refine ⟨δ,hδ,fun {x y} hxy => lt_of_le_of_lt (ciSup_le ?_) (half_lt_self he)⟩
  intro z
  exact (min_le_right _ _).trans (h (a := (z,x)) (b := (z,y))
    (by simp [Prod.dist_eq,hxy])).le

@[instance_reducible] def invariantMetric (E : Type) [AddCommGroup E] [MetricSpace E] [IsUniformAddGroup E] :
    MetricSpace E :=
  MetricSpace.ofDistTopology invDist
    (fun x => by simp [invDist])
    (fun x y => by unfold invDist; exact iSup_congr fun _ => by rw [dist_comm])
    inv_triangle (fun s => by
      rw [Metric.isOpen_iff]
      constructor
      · intro h x hx
        obtain ⟨δ,hδ,e⟩ := h _ hx
        exact ⟨min 1 δ,lt_min one_pos hδ,fun y hy => e (by
          rw [mem_ball,dist_comm]; exact inv_small hδ hy)⟩
      · intro h x hx
        obtain ⟨ε,he,e⟩ := h _ hx
        obtain ⟨δ,hδ,k⟩ := inv_control (E := E) he
        exact ⟨δ,hδ,fun y hy => e y (k (by rw [dist_comm]; exact hy))⟩)
    (fun x y h => dist_le_zero.mp (by
      have e := (inv_lower x y).trans h.le
      exact (min_le_iff.mp e).resolve_left one_pos.not_ge))

theorem invariant_iso :
    let _ := invariantMetric E
    IsIsometricVAdd E E := by
  let _ := invariantMetric E
  exact ⟨fun a => Isometry.of_dist_eq (fun x y => @inv_translation E _ d x y a)⟩

theorem invariant_complete [CompleteSpace E] :
    let _ := invariantMetric E
    CompleteSpace E := by
  have h : @IsUniformInducing E E (invariantMetric E).toUniformSpace d.toUniformSpace id := by
    apply (@Metric.isUniformInducing_iff E E (invariantMetric E).toPseudoMetricSpace
      d.toPseudoMetricSpace id).mpr
    constructor
    · apply (@Metric.uniformContinuous_iff E E (invariantMetric E).toPseudoMetricSpace
        d.toPseudoMetricSpace id).mpr
      exact fun δ hδ => ⟨_,lt_min one_pos hδ,fun _ _ h => inv_small hδ h⟩
    · intro ε he
      obtain ⟨δ,hδ,e⟩ := inv_control (E := E) he
      exact ⟨δ,hδ,fun h => e h⟩
  have hc : IsComplete (Set.range (id : E → E)) := by rw [range_id]; exact isComplete_univ
  exact @IsUniformInducing.completeSpace E E (invariantMetric E).toUniformSpace d.toUniformSpace id h hc

end Oka.Grauert.Cut
