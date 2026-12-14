module

public import ANNS.ChapterI.FlatSectionMap
public import ANNS.ChapterI.FlatChartChain

/-! # I.8.42. Chart formula for a pullback in parallel frames. -/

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


theorem coord_map (hf : ContMDiff I₀ J ∞ f)
    (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p)
    (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    coordinate D (P.sectionMap hc hd α) j y=
      ConnectionForms.coefficientAction F Fib p (actionCLE (F:=Fib)
        (P.factor hc hd A D i j y)).toContinuousLinearMap
        (FormPullback.pullback (mapChart hc hd A D f i j) (coordinate A α i) y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let z := (D.chart j).symm y
  let w := (mfderiv I₀ J f z) ∘ inverseTangent (D.chart j) y ∘ v
  let x := (A.chart i) (f z)
  let u := (fderiv ℝ (mapChart hc hd A D f i j) y) ∘ v
  have he : inverseTangent (A.chart i) x ∘ u=w := funext fun k ↦
    chart_chain (A.chart i) (D.chart j) (A.modelCover.chart_smooth i)
      (D.modelCover.chart_smooth j) hf hy hx (v k)
  have hm : coordinate A α i x u =
      c.transition (c.cover (A.point i)).choose (c.cover (f z)).choose (f z) •
      (show Fib from α (f z) w) := by
    rw [coord_eval hc A α i ((A.chart i).map_source hx),he]
    erw [(A.chart i).left_inv hx]
  rw [coord_eval hd D _ j hy]
  change d.transition (d.cover (D.point j)).choose (d.cover z).choose z •
      (P.val z • (show Fib from α (f z) w))=
    P.factor hc hd A D i j y • (coordinate A α i x u)
  rw [hm]
  unfold factor change
  have hm' := A.coefficientCover.source_subset i hx
  simp only [mul_smul]
  erw [c.transition_inverse (c.cover (A.point i)).choose (c.cover (f z)).choose hm' (c.cover (f z)).choose_spec,inv_smul_smul]

end Along

end ANNS.FlatMaps
