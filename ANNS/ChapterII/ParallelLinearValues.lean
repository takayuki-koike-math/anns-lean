module

public import ANNS.ChapterII.ParallelLinearEvaluation

/-! # ANNS II.3.65, II.3.73, II.3.83. Local constancy of the actual coefficient functions in arbitrary flat frames. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

omit [T2Space M] [SigmaCompactSpace M] in
theorem value_coordinate {U : Opens M} (a : Parallel.sectionGroup c hc A U)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source) :
    coordinate A a.val.val j (A.chart j x) Fin.elim0 =
      c.transition (c.cover (A.point j)).choose (c.cover x).choose x • value hc A U x a := by
  rw [FlatMaps.Along.coord_eval hc A a.val.val j ((A.chart j).map_source hx)]
  erw [(A.chart j).left_inv hx]
  exact congrArg (fun w ↦ c.transition (c.cover (A.point j)).choose (c.cover x).choose x •
    (show Fin r → ℂ from a.val.val x w)) (Subsingleton.elim _ _)

omit [T2Space M] [SigmaCompactSpace M] in
theorem locally_constant {U : Opens M} (a : Parallel.sectionGroup c hc A U)
    (i : J) {x : M} (hx : x ∈ U) (hi : x ∈ c.U i) :
    ∀ᶠ z in 𝓝 x, c.transition i (c.cover z).choose z • value hc A U z a =
                  c.transition i (c.cover x).choose x • value hc A U x a := by
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hy : A.chart j x ∈ Open.domain A U j :=
    ⟨(A.chart j).map_source hj,by
      change (A.chart j).symm (A.chart j x) ∈ U
      rwa [(A.chart j).left_inv hj]⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (Open.domain A U j).isOpen _ hy
  have h0 : Set.EqOn (extDeriv (coordinate A a.val.val j)) 0 (Metric.ball (A.chart j x) δ) := by
    intro y hy'
    rw [← c.nativePrimal_localD hc A,← Open.d_coordinate A (c.nativePrimalConnection hc A)
      U a.val j (hball hy')]
    change coordinate A (NativeOpenFlat.d c hc A U 0 a.val).val j y = 0
    rw [show NativeOpenFlat.d c hc A U 0 a.val = 0 from a.property]
    exact congrFun (map_zero (coordinateLM (p := 1) A j)) _
  let k := (c.cover (A.point j)).choose
  have e (z : M) (hz : z ∈ (A.chart j).source) (hi' : z ∈ c.U i) :
      c.transition i (c.cover z).choose z • value hc A U z a =
      c.transition i k z • coordinate A a.val.val j (A.chart j z) Fin.elim0 := by
    rw [value_coordinate hc A a j hz,← mul_smul]
    rw [c.cocycle i k _ z hi' (A.coefficientCover.source_subset j hz) (c.cover z).choose_spec]
  filter_upwards [(A.chart j).open_source.eventually_mem hj,(c.isOpen_U i).eventually_mem hi,
    (A.chart j).continuousAt hj |>.eventually (Metric.ball_mem_nhds _ hδ),
    FlatMaps.transition_constant c hc i k hi (A.coefficientCover.source_subset j hj)]
    with z hz hi' hb he
  have h := FormHomotopy.closed_zero_form_constant Metric.isOpen_ball
    (convex_ball (A.chart j x) δ).isPreconnected ((a.val.property.1 j).mono hball)
    h0 hb (Metric.mem_ball_self hδ)
  rw [e z hz hi',e x hj hi,he,h]

end ANNS.ChapterII.LocalDeRham.LinearPull
