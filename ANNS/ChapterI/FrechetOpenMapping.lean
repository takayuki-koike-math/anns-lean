module

public import ANNS.ChapterI.FrechetAlmostOpen
public import ANNS.ChapterI.StrictLFComplete
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! # ANNS I.6.46--47: open mapping in Frechet spaces

Successive corrections are controlled by a shrinking additive neighborhood
basis. Thus no homogeneity property of a compatible metric is presumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped Pointwise

namespace ANNS.FrechetOpen

section Group
variable {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]

omit [UniformSpace E] [IsUniformAddGroup E] in
/-- Small successive corrections control every finite tail. -/
theorem difference_mem (U : ℕ → Set E) (hU0 : ∀ n, 0 ∈ U n)
    (hadd : ∀ n, U (n + 1) + U (n + 1) ⊆ U n)
    (x : ℕ → E) (hx : ∀ n, x (n + 1) - x n ∈ U (n + 1)) {m n : ℕ} (hmn : m ≤ n) :
    x n - x m ∈ U m := by
  exact Nat.decreasingInduction'
    (fun k _ _ hk ↦ hadd k ⟨x n - x (k + 1), hk, x (k + 1) - x k, hx k,
      sub_add_sub_cancel _ _ _⟩) hmn (by simpa only [sub_self] using hU0 n)

/-- The correction sequence is Cauchy in the original additive uniformity. -/
theorem cauchySeq_of_small_increments {U : ℕ → Set E} (hU : (𝓝 (0 : E)).HasAntitoneBasis U)
    (hadd : ∀ n, U (n + 1) + U (n + 1) ⊆ U n)
    (x : ℕ → E) (hx : ∀ n, x (n + 1) - x n ∈ U (n + 1)) : CauchySeq x := by
  have hb := hU.toHasBasis.comap (fun p : E × E ↦ p.1 - p.2)
  rw [← uniformity_eq_comap_nhds_zero_swapped E] at hb
  rw [hb.cauchySeq_iff']
  intro m _
  exact ⟨m, fun n hmn ↦ difference_mem U (fun n ↦ mem_of_mem_nhds (hU.mem n)) hadd x hx hmn⟩

end Group

section Approximation
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
variable [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] [FirstCountableTopology F]

omit [ContinuousSMul ℝ F] in
/-- Completeness upgrades closure-neighborhood images to actual neighborhood images. -/
theorem image_mem_nhds (f : E →L[ℝ] F)
    (happrox : ∀ U ∈ 𝓝 (0 : E), closure (f '' U) ∈ 𝓝 (0 : F))
    {W : Set E} (hW : W ∈ 𝓝 (0 : E)) : f '' W ∈ 𝓝 (0 : F) := by
  classical
  obtain ⟨u, hu, hup⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  obtain ⟨N, hN⟩ := hu.mem_iff.mp hW
  let U (n : ℕ) := u (N + 1 + n)
  have hU : (𝓝 (0 : E)).HasAntitoneBasis U := by
    refine ⟨hu.toHasBasis.to_hasBasis ?_ ?_, ?_⟩
    · intro n _
      exact ⟨n, trivial, hu.antitone (by omega)⟩
    · intro n _
      exact ⟨N + 1 + n, trivial, Subset.rfl⟩
    · intro i j hij
      exact hu.antitone (by omega)
  have hUadd (n : ℕ) : U (n + 1) + U (n + 1) ⊆ U n := by
    simpa only [U, Nat.add_assoc] using (hup (N + 1 + n)).2.2.1
  have hUclosure : closure (U 0) ⊆ W := by
    simpa only [U, Nat.add_zero] using (hup N).2.2.2.trans hN
  obtain ⟨v, hv⟩ := (𝓝 (0 : F)).exists_antitone_basis
  have hchoose (n : ℕ) : ∃ V : Set F,
      V ⊆ closure (f '' U (n + 1)) ∩ v n ∧ IsOpen V ∧ 0 ∈ V :=
    mem_nhds_iff.mp (inter_mem (happrox _ (hU.mem (n + 1))) (hv.mem n))
  choose V hVsub hVopen hVzero using hchoose
  apply mem_of_superset ((hVopen 0).mem_nhds (hVzero 0))
  intro y hy
  have hstep (n : ℕ) (x : E) (hx : y - f x ∈ V n) :
      ∃ z : E, z - x ∈ U (n + 1) ∧ y - f z ∈ V (n + 1) := by
    have hcl := (hVsub n hx).1
    have hn : {a : F | (y - f x) - a ∈ V (n + 1)} ∈ 𝓝 (y - f x) := by
      exact ((hVopen (n + 1)).preimage (continuous_const.sub continuous_id)).mem_nhds
        (by change y - f x - (y - f x) ∈ V (n + 1); simpa only [sub_self] using hVzero (n + 1))
    obtain ⟨a, ha, w, hw, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hn
    change y - f x - f w ∈ V (n + 1) at ha
    refine ⟨x + w, by simpa only [add_sub_cancel_left] using hw, ?_⟩
    simpa only [map_add, sub_add_eq_sub_sub] using ha
  let x : ∀ n, {x : E // y - f x ∈ V n} := fun n ↦ Nat.recOn n
    ⟨0, by simpa only [map_zero, sub_zero] using hy⟩
    (fun k xk ↦ ⟨(hstep k xk.val xk.property).choose, (hstep k xk.val xk.property).choose_spec.2⟩)
  have hx0 : (x 0).val = 0 := rfl
  have hinc (n : ℕ) : (x (n + 1)).val - (x n).val ∈ U (n + 1) :=
    (hstep n (x n).val (x n).property).choose_spec.1
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_small_increments hU hUadd (fun n ↦ (x n).val) hinc)
  have hzU : z ∈ closure (U 0) := by
    apply mem_closure_of_tendsto hz
    apply Eventually.of_forall
    intro n
    have h := difference_mem U (fun n ↦ mem_of_mem_nhds (hU.mem n)) hUadd
      (fun n ↦ (x n).val) hinc (Nat.zero_le n)
    simpa only [hx0, sub_zero] using h
  have hr : Tendsto (fun n ↦ y - f (x n).val) atTop (𝓝 (0 : F)) := by
    apply hv.toHasBasis.tendsto_right_iff.mpr
    intro n _
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hv.antitone hk (hVsub k (x k).property).2
  have heq : y - f z = 0 := tendsto_nhds_unique
    (((continuous_const.sub f.continuous).tendsto z).comp hz) hr
  exact ⟨z, hUclosure hzU, (sub_eq_zero.mp heq).symm⟩

omit [ContinuousSMul ℝ F] in
/-- The general complete, first-countable almost-open mapping principle. -/
theorem isOpenMap_of_closure_images (f : E →L[ℝ] F)
    (happrox : ∀ U ∈ 𝓝 (0 : E), closure (f '' U) ∈ 𝓝 (0 : F)) : IsOpenMap f := by
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro A hA
  exact mem_of_superset (image_mem_nhds f happrox hA) (image_preimage_subset _ _)

/-- ANNS I.6.47's stronger intermediate conclusion: a nonmeagre range makes the map open. -/
theorem isOpenMap_of_nonmeagre (f : E →L[ℝ] F) (hf : ¬ IsMeagre (Set.range f)) :
    IsOpenMap f :=
  isOpenMap_of_closure_images f (fun _ hU ↦ closure_image_mem_nhds f.toLinearMap hf hU)

/-- A linear map with nonmeagre range is surjective. -/
theorem surjective_of_nonmeagre (f : E →L[ℝ] F) (hf : ¬ IsMeagre (Set.range f)) :
    Surjective f := by
  have ho : IsOpen (Set.range f) := by
    simpa only [image_univ] using isOpenMap_of_nonmeagre f hf univ isOpen_univ
  apply LinearMap.range_eq_top.mp
  apply f.toLinearMap.range.eq_top_of_nonempty_interior'
  rw [show (f.toLinearMap.range : Set F) = Set.range f from rfl, ho.interior_eq]
  exact ⟨f 0, mem_range_self 0⟩

/-- ANNS I.6.47: the range is meagre or the map is surjective. -/
theorem meagre_or_surjective (f : E →L[ℝ] F) : IsMeagre (Set.range f) ∨ Surjective f := by
  by_cases h : IsMeagre (Set.range f)
  · exact Or.inl h
  · exact Or.inr (surjective_of_nonmeagre f h)

/-- ANNS I.6.46 for complete metrizable locally convex source and Baire target. -/
theorem isOpenMap_surjective [BaireSpace F] (f : E →L[ℝ] F) (hf : Surjective f) :
    IsOpenMap f := by
  apply isOpenMap_of_nonmeagre f
  rw [hf.range_eq]
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

end Approximation

section Frechet
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
variable [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
variable [IsUniformAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
variable [CompleteSpace F] [FirstCountableTopology F]

/-- The Fréchet open mapping theorem, stated using the original complete uniform structures. -/
theorem isOpenMap_frechet (f : E →L[ℝ] F) (hf : Surjective f) : IsOpenMap f := by
  let : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact isOpenMap_surjective f hf

end Frechet

end ANNS.FrechetOpen
