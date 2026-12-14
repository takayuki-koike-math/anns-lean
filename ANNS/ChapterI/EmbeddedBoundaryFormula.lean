module

public import ANNS.ChapterI.EmbeddedBoundarySlices
public import ANNS.ChapterI.EmbeddedBoundaryIntrinsic

/-! # The signed integration formula for I.8.22 in slice coordinates

The source dimension is n+1 and q is its codimension in the ambient space.
Both currents are continuous on the usual LF test spaces.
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

namespace ANNS.EmbeddedBoundary
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instFinalModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFinalModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFinalModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFinalFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable [T2Space M] [SigmaCompactSpace M] {ι : Type*}
    (K : CompactExhaustion M)

theorem Atlas.boundaryCurrent_closed (B : Atlas E Y (n+1) ι) (q : ℕ) :
    currentD A K q (B.boundaryCurrent A K)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [currentD_apply]
  change _ * B.boundaryValue A K (testDCLM A K f)=0
  rw [← B.stokes A K,testD_square,map_zero,mul_zero]

theorem stokes_of_slices (hp : IsProperMap (Subtype.val : Y → M))
    (c : ι → Slice E Y n) (hc : ∀ x ∈ Y,∃ i,x ∈ (c i).chart.source)
    (ho : ∀ i j,(c i).patch.Agrees (c j).patch) (q : ℕ) :
    currentD A K q ((ofSlices hp c hc ho).current A K) =
      ((-1 : ℂ)^(q+1)) • (ofSlices hp c hc ho).boundaryCurrent A K :=
  (ofSlices hp c hc ho).current_stokes A K q

/-- When one chart contains the compact support, this is the single oriented
boundary integral of the given form, with no partition weight. -/
theorem Atlas.single_face (B : Atlas E Y n ι) (i : ι)
    (f : (A.formCover (Fin n)).TestSpace K) (L : Compacts M)
    (hL : (L : Set M) ⊆ B.patches i) (hf : f.val ∈ (A.formCover (Fin n)).supported L) :
    B.boundaryCurrent A K f = (B.patch i).trace A f.val := by
  change B.boundaryValue A K f=_
  have hd := smoothD_supported A L.isCompact.isClosed f.val hf
  rw [← B.stokes A K,B.current_apply A K _ L (B.partition L) hd]
  exact (B.total_patch A (B.partition L) L i hL _ hd hd).trans
    ((B.patch i).local_stokes A B.closed L hL f.val hf)

end ANNS.EmbeddedBoundary
