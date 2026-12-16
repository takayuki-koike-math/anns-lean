module

public import ANNS.ChapterII.ParallelLinearFrame
public import ANNS.ChapterII.ParallelLinearFiber

/-! # ANNS II.3.65, II.3.73, II.3.83. A morphism of local systems has locally constant rectangular matrices. -/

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
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M}
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (a : Arrows hc hd A D f)

open Filter Topology

theorem fiber_parallel_apply (i : J) (j : L) (y : N)
    (hi : f y ∈ c.U i) (hj : y ∈ d.U j) (v : Fin r → ℂ) :
    ∀ᶠ w in 𝓝 y, Rect.matrix c d f (fiber hc hd A D a) i j w v =
      Rect.matrix c d f (fiber hc hd A D a) i j y v := by
  obtain ⟨U,hu,_,hU⟩ := shrink E ⊤ (f y) trivial
  obtain ⟨z,hz,he⟩ := realize_at hc A hu i hi v
  filter_upwards [(f.hom.continuous.tendsto y).eventually he,
    (pre f U).isOpen.eventually_mem (show y ∈ pre f U from hu),
    locally_constant hd D (component hc hd A D a U z) j hu hj] with w hw hw' ht
  rw [Rect.matrix_apply,Rect.matrix_apply,← hz,← hw,
    fiber_apply hc hd A D a (y := y) hu z,fiber_apply hc hd A D a (y := w) (U := U) hw' z]
  exact ht

def recover : Rect.Hom c d f r s where
  val := fiber hc hd A D a
  property i j y hi hj := by
    let b := Pi.basisFun ℂ (Fin r)
    exact (eventually_all.mpr fun k ↦ fiber_parallel_apply hc hd A D a i j y hi hj (b k)
      ).mono fun _ h ↦ b.ext h

theorem recover_value {U : Opens M} {y : N} (hy : f y ∈ U)
    (z : Parallel.sectionGroup c hc A U) :
    (recover hc hd A D a).val y (value hc A U (f y) z) =
      value hd D (pre f U) y (component hc hd A D a U z) :=
  fiber_apply hc hd A D a hy z

end ANNS.ChapterII.LocalDeRham.LinearPull
