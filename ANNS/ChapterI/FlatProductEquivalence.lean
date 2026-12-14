module

public import ANNS.ChapterI.FlatMapEquivalence
public import ANNS.ChapterI.VerticalGauge

/-! # I.8.42. Cohomology of cylinders with arbitrary parallel identifications. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData CousinData.Cocycle LinearOpenPresheaf
variable {ι T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [Group G] [TopologicalSpace G] {d : Cocycle ι (T × M) G} {U V : Opens M}

open NativeOpenFlat
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace ℝ T] [IsManifold 𝓘(ℝ,ℝ) ∞ T] [T2Space T] [SigmaCompactSpace T] [ContractibleSpace T]

local instance charts : ChartedSpace (ℝ × E) (T × M) := prodChartedSpace ℝ T E M
local instance smooth : IsManifold 𝓘(ℝ,ℝ × E) ∞ (T × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod T M

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,ℝ × E)


omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [T2Space T] [SigmaCompactSpace T]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,ℝ) ∞ T] [ContractibleSpace T] in
theorem smooth_snd : ContMDiff L J ∞ (Prod.snd : T × M → M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [T2Space T] [SigmaCompactSpace T]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,ℝ) ∞ T] [ContractibleSpace T] in
theorem smooth_slice (a : T) : ContMDiff J L ∞ (slice M a) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk contMDiff_id

variable {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]

variable {κ : Type*} {c : Cocycle κ M G} (P : Along c d Prod.snd)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E:=ℝ × E) (Fin r → ℂ) (d.NativeFiber (F:=Fin r → ℂ) hd))

def productEquiv (p : ℕ) : Cohomology c hc A ⊤ p ≃ₗ[ℂ] Cohomology d hd D ⊤ p :=
  P.topEquiv hc hd A D smooth_snd (fun W _h ↦ (preProduct T W).contractibleSpace) p

theorem productEquiv_symm (a : T) (p : ℕ) (x : Cohomology d hd D ⊤ p) :
    (productEquiv P hc hd A D p).symm x =
      (reverse P (s:=slice M a) (fun _ ↦ rfl) (slice M a).continuous).onTop
        hd hc D A (smooth_slice a) p x :=
  P.inverse_section hc hd A D smooth_snd (fun W _h ↦ (preProduct T W).contractibleSpace)
    (smooth_slice a) (fun _ ↦ rfl) p x

theorem slices_eq (a b : T) (p : ℕ) :
    (reverse P (s:=slice M a) (fun _ ↦ rfl) (slice M a).continuous).onTop
        hd hc D A (smooth_slice a) p =
    (reverse P (s:=slice M b) (fun _ ↦ rfl) (slice M b).continuous).onTop
        hd hc D A (smooth_slice b) p := by
  apply LinearMap.ext
  intro x
  exact (productEquiv_symm P hc hd A D a p x).symm.trans (productEquiv_symm P hc hd A D b p x)

end ANNS.FlatMaps
