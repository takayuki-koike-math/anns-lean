module

public import ANNS.ChapterI.FlatAlong
public import ANNS.ChapterI.LocalFlatGaugeCoordinates
public import ANNS.ChapterI.ManifoldExteriorPullback

/-! # I.8.42. Tangent pullback followed by a flat coefficient identification. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {ι κ M N G : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group G] [TopologicalSpace G]
    {c : Cocycle ι M G} {d : Cocycle κ N G} {f : N → M}

open Bundle BundleConnection.Primal CousinData.Cocycle ChartTangentMaps
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (P : Along c d f) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,F)
local notation "Fib" => (Fin r → ℂ)

namespace Along


def sectionMap (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p) :
    Section (E:=F) (B:=d.NativeFiber (F:=Fib) hd) p :=
  fun y ↦ ((actionCLE (F:=Fib) (P.val y)).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap
    ((α (f y)).compContinuousLinearMap (mfderiv I₀ J f y))

def factor (i : A.Index) (j : D.Index) (y : F) : G :=
  change c d f P.val (c.cover (A.point i)).choose (d.cover (D.point j)).choose ((D.chart j).symm y)

def mapChart (f : N → M) (i : A.Index) (j : D.Index) : F → E :=
  A.chart i ∘ f ∘ (D.chart j).symm

theorem coord_eval (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p) (i : A.Index)
    {x : E} (hx : x ∈ (A.chart i).target) (v : Fin p → E) :
    coordinate A α i x v =
      c.transition (c.cover (A.point i)).choose (c.cover ((A.chart i).symm x)).choose
        ((A.chart i).symm x) •
      (show Fib from α ((A.chart i).symm x) (inverseTangent (A.chart i) x ∘ v)) := by
  have h := (c.flatVectorCore (F:=Fib) hc).localTriv_continuousLinearMapAt
    (A.coefficientCover.source_subset i ((A.chart i).map_target hx))
  exact congrArg (fun L ↦ L (α ((A.chart i).symm x) (inverseTangent (A.chart i) x ∘ v))) h

theorem factor_constant (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    P.factor hc hd A D i j =ᶠ[𝓝 y] (fun _ ↦ P.factor hc hd A D i j y) :=
  ((D.chart j).continuousAt_symm hy).eventually
    (P.parallel _ _ _ (A.coefficientCover.source_subset i hx)
      (D.coefficientCover.source_subset j ((D.chart j).map_target hy)))

end Along

end ANNS.FlatMaps
