module

public import ANNS.ChapterII.ParallelLinearAction
public import ANNS.ChapterII.ParallelLinearMaps

/-! # ANNS II.3.65, II.3.73, II.3.83. Expression of the tangent pullback in parallel charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Rect.Hom

open Set Function Filter Topology CousinData CousinData.Cocycle
open scoped ContDiff Manifold
set_option synthInstance.maxSize 65536
variable {ι κ M N G H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {c : Cocycle ι M G} {d : Cocycle κ N H} {f : N → M}
    {r s : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)]

open Bundle BundleConnection.Primal ChartTangentMaps
variable [ContinuousSMul G (Fin r → ℂ)] [ContinuousSMul H (Fin s → ℂ)]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    (W : N → (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ))
    (P : Hom c d f r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    {p : ℕ}

local notation "J" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,F)
local notation "Fib" => (Fin r → ℂ)
local notation "Fout" => (Fin s → ℂ)

def sectionMap (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p) :
    Section (E:=F) (B:=d.NativeFiber (F:=Fout) hd) p :=
  fun y ↦ ((P.val y).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap
    ((α (f y)).compContinuousLinearMap (mfderiv I₀ J f y))

def factor (i : A.Index) (j : D.Index) (y : F) : Fib →ₗ[ℂ] Fout :=
  matrix c d f P.val (c.cover (A.point i)).choose (d.cover (D.point j)).choose ((D.chart j).symm y)

def mapChart (f : N → M) (i : A.Index) (j : D.Index) : F → E :=
  A.chart i ∘ f ∘ (D.chart j).symm

theorem factor_constant (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    P.factor hc hd A D i j =ᶠ[𝓝 y] (fun _ ↦ P.factor hc hd A D i j y) :=
  ((D.chart j).continuousAt_symm hy).eventually
    (P.parallel _ _ _ (A.coefficientCover.source_subset i hx)
      (D.coefficientCover.source_subset j ((D.chart j).map_target hy)))

section
def rawSection (f : N → M) (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p) :
    Section (E:=F) (B:=d.NativeFiber (F:=Fout) hd) p :=
  fun y ↦ ((W y).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap
    ((α (f y)).compContinuousLinearMap (mfderiv I₀ J f y))

def rawFactor (f : N → M) (i : A.Index) (j : D.Index) (y : F) : Fib →ₗ[ℂ] Fout :=
  matrix c d f W (c.cover (A.point i)).choose (d.cover (D.point j)).choose ((D.chart j).symm y)

theorem raw_coord_map (hf : ContMDiff I₀ J ∞ f)
    (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p)
    (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    coordinate D (rawSection W hc hd f α) j y=
      Rect.action F p (rawFactor W hc hd A D f i j y).toContinuousLinearMap
        (FormPullback.pullback (mapChart hc hd A D f i j) (coordinate A α i) y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let z := (D.chart j).symm y
  let w := (mfderiv I₀ J f z) ∘ inverseTangent (D.chart j) y ∘ v
  let x := (A.chart i) (f z)
  let u := (fderiv ℝ (mapChart hc hd A D f i j) y) ∘ v
  have he : inverseTangent (A.chart i) x ∘ u=w := funext fun k ↦
    FlatMaps.chart_chain (A.chart i) (D.chart j) (A.modelCover.chart_smooth i)
      (D.modelCover.chart_smooth j) hf hy hx (v k)
  have hm : coordinate A α i x u =
      c.transition (c.cover (A.point i)).choose (c.cover (f z)).choose (f z) •
      (show Fib from α (f z) w) := by
    rw [FlatMaps.Along.coord_eval hc A α i ((A.chart i).map_source hx),he]
    erw [(A.chart i).left_inv hx]
  rw [FlatMaps.Along.coord_eval hd D _ j hy]
  change d.transition (d.cover (D.point j)).choose (d.cover z).choose z •
      (W z (show Fib from α (f z) w))=
    rawFactor W hc hd A D f i j y (coordinate A α i x u)
  rw [hm]
  unfold rawFactor
  rw [matrix_apply]
  have hm' := A.coefficientCover.source_subset i hx
  erw [c.transition_inverse (c.cover (A.point i)).choose (c.cover (f z)).choose hm' (c.cover (f z)).choose_spec,inv_smul_smul]
end

theorem coord_map (hf : ContMDiff I₀ J ∞ f)
    (α : Section (E:=E) (B:=c.NativeFiber (F:=Fib) hc) p)
    (i : A.Index) (j : D.Index) {y : F}
    (hy : y ∈ (D.chart j).target) (hx : f ((D.chart j).symm y) ∈ (A.chart i).source) :
    coordinate D (P.sectionMap hc hd α) j y=
      Rect.action F p (P.factor hc hd A D i j y).toContinuousLinearMap
        (FormPullback.pullback (mapChart hc hd A D f i j) (coordinate A α i) y) :=
  raw_coord_map P.val hc hd A D hf α i j hy hx

end ANNS.ChapterII.LocalDeRham.Rect.Hom
