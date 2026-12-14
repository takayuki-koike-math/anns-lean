module

public import ANNS.ChapterI.FlatInducedMap
public import ANNS.ChapterI.LinearOpenPush
public import ANNS.ChapterI.NativeRestrictionDescent

/-! # I.8.42. Direct-image comparison for arbitrary covers. -/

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

open LinearOpenPresheaf NativeCechForms NativeOpenFlat NativePrimalPresheaf
variable (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
local notation "φ" => (ContinuousMap.mk f (ContMDiff.continuous hf))

def pushMap (p : ℕ) : Hom (presheaf A p) ((presheaf D p).push φ) where
  component U := P.pull hc hd A D hf (U:=U) (V:=pre φ U) (fun _ h ↦ h) p
  natural _ W i α := (P.pull_restrict hc hd A D hf (V:=pre φ W) (U:=W)
    (fun _ h ↦ h) (fun _ h ↦ h) i (pre_mono φ i) α).symm

def IsoOn (U : Opens M) : Prop := ∀ p,
  Bijective (P.induced hc hd A D hf (U:=U) (V:=pre φ U) (fun _ h ↦ h) p)

theorem iso_cover [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    {τ : Type*} (U : τ → Opens M)
    (h : ∀ p (t : Fin (p+1) → τ),P.IsoOn hc hd A D hf (intersection U t)) :
    P.IsoOn hc hd A D hf (ambient U) := by
  intro p
  let δ := presheafD A (c.nativePrimalConnection hc A)
  let ε := presheafD D (d.nativePrimalConnection hd D)
  exact LinearOpenComplex.localMap_bijective_of_intersections
    (presheaf A) (fun j ↦ (presheaf D j).push φ) δ (fun j ↦ (ε j).push φ)
    (fun j W α ↦ d_square c hc A W j α)
    (fun j W α ↦ d_square d hd D (pre φ W) j α)
    (P.pushMap hc hd A D hf)
    (fun j W α ↦ P.pull_d hc hd A D hf (U:=W) (V:=pre φ W) (fun _ h ↦ h) j α)
    U (presheaf_augmentationExact A U)
    (fun j ↦ (presheaf D j).push_aug φ U
      (presheaf_augmentationExact D (fun i ↦ pre φ (U i)) j))
    (presheaf_rows A U)
    (fun j ↦ (presheaf D j).push_rows φ U (presheaf_rows D (fun i ↦ pre φ (U i)) j))
    h p

end Along

end ANNS.FlatMaps
