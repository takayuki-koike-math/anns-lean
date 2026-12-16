module

public import ANNS.ChapterII.ParallelLinearRealize

/-! # ANNS II.3.65, II.3.73, II.3.83. Existence and uniqueness of the parallel pullback along a continuous base map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B C : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N C}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)]
    [DistribMulAction C (Fin s → ℂ)] [SMulCommClass C ℂ (Fin s → ℂ)]
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M} (P : Rect.Hom c d f r s)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))

open Filter Topology

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [ContinuousSMul C (Fin s → ℂ)] in
theorem matrix_value {U : Opens M} (z : Parallel.sectionGroup c hc A U)
    (i : J) (j : L) {y : N} (hi : f y ∈ c.U i) :
    Rect.matrix c d f P.val i j y
        (c.transition i (c.cover (f y)).choose (f y) • value hc A U (f y) z) =
      d.transition j (d.cover y).choose y • P.val y (value hc A U (f y) z) := by
  rw [Rect.matrix_apply,c.transition_inverse i _ hi (c.cover (f y)).choose_spec,inv_smul_smul]

omit [T2Space M] [SigmaCompactSpace M] in
theorem transport_exists (U : Opens M) (z : Parallel.sectionGroup c hc A U) :
    ∃! b : Parallel.sectionGroup d hd D (pre f U), ∀ y ∈ pre f U,
      value hd D (pre f U) y b = P.val y (value hc A U (f y) z) := by
  apply (realize_iff hd D (pre f U) (fun y ↦ P.val y (value hc A U (f y) z))).mpr
  intro y hy
  obtain ⟨i,hi⟩ := c.cover (f y)
  obtain ⟨j,hj⟩ := d.cover y
  refine ⟨j,hj,?_⟩
  filter_upwards [P.parallel i j y hi hj,
    (f.hom.continuous.tendsto y).eventually ((c.isOpen_U i).eventually_mem hi),
    (f.hom.continuous.tendsto y).eventually (locally_constant hc A z i hy hi)]
    with w he hw hz
  rw [← matrix_value P hc A z i j (y := w) hw,← matrix_value P hc A z i j (y := y) hi,he,hz]

end ANNS.ChapterII.LocalDeRham.LinearPull
