module

public import ANNS.ChapterI.GreeneProjection

/-! # Small rank-one perturbations preserve a closed constraint on all components
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] {k : ℕ} {K : Set E} {T : E → H →ₗ[ℝ] ℝ}
variable [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    {D : Set (Fin k → H)}

def Allowed (D : Set (Fin k → H)) (h : H) : Prop :=
  ∀ p ∈ D,∀ t : ℝ,0 < t → t < 1 → ∀ b : Fin k → ℝ,‖b‖ < t →
    (fun i ↦ (1-t) • p i + b i • h) ∈ D

def Good (K : Set E) (T : E → H →ₗ[ℝ] ℝ) (a : Fin k → H) (D : Set (Fin k → H)) :
    Set D := {p | ∀ x ∈ K,∃ i,T x (a i + p.val i) ≠ 0}

theorem dense_good (hk : finrank ℝ E < k) (a : Fin k → H)
    (ht : ∀ f,DifferentiableOn ℝ (fun x ↦ T x f) K)
    {h : H} (hh : ∀ x ∈ K,T x h ≠ 0) (hd : Allowed D h) : Dense (Good K T a D) := by
  intro p
  rw [mem_closure_iff]
  intro V hV hp
  obtain ⟨W,hw,rfl⟩ := (isOpen_induced_iff (f := (Subtype.val : D → Fin k → H))).mp hV
  let P : ℝ × (Fin k → ℝ) → Fin k → H :=
    fun w i ↦ (1-w.1) • p.val i + w.2 i • h
  have hP : Continuous P := by unfold P; fun_prop
  have hmem : (0 : ℝ × (Fin k → ℝ)) ∈ P ⁻¹' W := by
    change p.val ∈ W at hp
    simpa [P,mem_preimage] using hp
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((hw.preimage hP).mem_nhds hmem)
  obtain ⟨t,ht₀,ht₁⟩ := exists_between (lt_min hr zero_lt_one)
  obtain ⟨ht₂,ht₃⟩ := lt_min_iff.mp ht₁
  obtain ⟨b,hb,hn⟩ := (dense_column hk ht (fun i ↦ a i + (1-t) • p.val i) hh).exists_mem_open
    Metric.isOpen_ball (Metric.nonempty_ball.mpr ht₀)
  rw [Metric.mem_ball,dist_zero_right] at hn
  refine ⟨⟨P (t,b),hd p.val p.property t ht₀ ht₃ b hn⟩,?_,?_⟩
  · change (t,b) ∈ P ⁻¹' W
    apply hsub
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht₀]
    exact max_lt ht₂ (hn.trans ht₂)
  · intro x hx
    obtain ⟨i,hi⟩ := hb x hx
    exact ⟨i,by simpa only [P,add_assoc] using hi⟩

end ANNS.GreeneWu
