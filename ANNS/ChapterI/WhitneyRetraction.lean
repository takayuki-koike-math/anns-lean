module

public import ANNS.ChapterI.WhitneyVectorApproximation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The smooth-retraction step in ANNS I.8.12

The approximation precision is constructed from the distance to the complement
of the actual open neighborhood. The whole affine homotopy stays in that
neighborhood, so composition with the retraction is justified pointwise.
Construction of a tubular retraction for an arbitrary manifold remains separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Metric
open scoped ContDiff Topology Manifold

namespace ANNS.WhitneyRetraction

theorem exists_precision {X F : Type*} [TopologicalSpace X] [MetricSpace F]
    {f : X → F} (hf : Continuous f) {U : Set F} (hU : IsOpen U) (hm : ∀ x,f x ∈ U) :
    ∃ ε : X → ℝ,Continuous ε ∧ (∀ x,0<ε x) ∧ ∀ x,ball (f x) (ε x) ⊆ U := by
  by_cases hc : Uᶜ.Nonempty
  · refine ⟨fun x ↦ infDist (f x) Uᶜ,(continuous_infDist_pt _).comp hf,?_,?_⟩
    · intro x
      apply (infDist_pos_iff_notMem_closure hc).mp
      rw [hU.isClosed_compl.closure_eq]
      simpa only [mem_compl_iff,not_not] using hm x
    · intro x y hy
      by_contra hn
      have hle : infDist (f x) Uᶜ ≤ dist (f x) y := infDist_le_dist_of_mem hn
      have hlt := mem_ball.mp hy
      rw [dist_comm] at hlt
      exact (not_lt_of_ge hle) hlt
  · have he : U=univ := by
      simpa only [not_nonempty_iff_eq_empty,compl_empty_iff] using hc
    exact ⟨fun _ ↦ 1,continuous_const,fun _ ↦ zero_lt_one,by simp [he]⟩

variable {E F G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace G N]

theorem exists_relative_smooth_map (i : N → F) (hi : Continuous i)
    (r : F → N) {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ r U)
    (hiU : ∀ y,i y ∈ U) (hri : ∀ y,r (i y)=y)
    {f : M → N} (hf : Continuous f) {S : Set M} (hS : IsClosed S)
    (hloc : ∀ x ∈ S,∃ V ∈ 𝓝 x,∃ g : M → F,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g V ∧ EqOn g (i ∘ f) (V ∩ S)) :
    ∃ g : M → N,∃ hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ g,
      EqOn g f S ∧ Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ S) := by
  obtain ⟨ε,hε,hpos,hball⟩ := exists_precision (hi.comp hf) hU (fun x ↦ hiU (f x))
  obtain ⟨g,hg,hclose,hge,_⟩ :=
    WhitneyVectorApproximation.exists_relative_approximation_of_local
      (E := E) (hi.comp hf) hS hloc hε hpos
  have hgm (x : M) : g x ∈ U := hball x (hclose x)
  have hgr : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ (r ∘ g) := hr.comp_contMDiff hg hgm
  have hgre : EqOn (r ∘ g) f S := by
    intro x hx
    change r (g x)=f x
    rw [hge hx]
    exact hri (f x)
  let H := ContinuousMap.Homotopy.affine (⟨i ∘ f,hi.comp hf⟩ : C(M,F)) ⟨g,hg.continuous⟩
  have hHU (z : unitInterval × M) : H z ∈ U := by
    apply hball z.2
    change AffineMap.lineMap (i (f z.2)) (g z.2) (z.1 : ℝ) ∈ ball (i (f z.2)) (ε z.2)
    exact (convex_ball _ _).lineMap_mem (mem_ball_self (hpos z.2)) (hclose z.2) z.1.property
  refine ⟨r ∘ g,hgr,hgre,⟨{toHomotopy := ?_,prop' := ?_}⟩⟩
  · refine {
      toFun := fun z ↦ r (H z)
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
    }
    · exact hr.continuousOn.comp_continuous H.continuous hHU
    · intro x
      change r (H (0,x))=f x
      rw [H.apply_zero]
      exact hri (f x)
    · intro x
      change r (H (1,x))=r (g x)
      rw [H.apply_one]
      rfl
  · intro t x hx
    change r (AffineMap.lineMap (i (f x)) (g x) (t : ℝ))=f x
    rw [hge hx]
    simp only [comp_apply,AffineMap.lineMap_same]
    exact hri (f x)

theorem exists_smooth_homotopic (i : N → F) (hi : Continuous i)
    (r : F → N) {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ r U)
    (hiU : ∀ y,i y ∈ U) (hri : ∀ y,r (i y)=y)
    {f : M → N} (hf : Continuous f) :
    ∃ g : M → N,∃ hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ g,
      Nonempty (ContinuousMap.Homotopy ⟨f,hf⟩ ⟨g,hg.continuous⟩) := by
  obtain ⟨g,hg,_,hH⟩ := exists_relative_smooth_map (E := E) i hi r hU hr hiU hri hf
    (S := ∅) isClosed_empty (fun _ hx ↦ False.elim hx)
  exact ⟨g,hg,⟨hH.some.toHomotopy⟩⟩

end ANNS.WhitneyRetraction
