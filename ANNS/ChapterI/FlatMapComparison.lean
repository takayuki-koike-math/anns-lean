module

public import ANNS.ChapterI.FlatMapContractible
public import ANNS.ChapterI.FlatMapDescent
public import ANNS.ChapterI.NativeCollarRestriction

/-! # I.8.42. Comparison for maps with contractible inverse images of contractible opens. -/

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

variable [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    (hi : ∀ W : Opens M, ContractibleSpace W →
      ContractibleSpace (pre (ContinuousMap.mk f (ContMDiff.continuous hf)) W))
include hi

theorem iso_chart (χ : OpenPartialHomeomorph M E) (V : Opens M)
    (hV : (V : Set M) ⊆ χ.source) : P.IsoOn hc hd A D hf V := by
  let W := OpenChartDomains.image χ V
  have hcov : ambient (OpenBallCover.cover W)=W := by
    apply le_antisymm
    · exact iSup_le fun i ↦ OpenBallCover.cover_subset W i
    · exact fun x hx ↦ Opens.mem_iSup.mpr (OpenBallCover.covers W x hx)
  let U := fun i ↦ OpenChartDomains.preimage χ (OpenBallCover.cover W i)
  have he : ambient U=V := by
    unfold U
    rw [OpenChartDomains.preimage_ambient,hcov,OpenChartDomains.preimage_image χ V hV]
  rw [← he]
  apply P.iso_cover hc hd A D hf
  intro p t
  let Z := intersection (OpenBallCover.cover W) t
  have ht : intersection U t=OpenChartDomains.preimage χ Z :=
    OpenChartDomains.preimage_intersection χ _ p t
  rw [ht]
  by_cases hz : (Z : Set E).Nonempty
  · let := (OpenBallCover.intersection_convex W p t).contractibleSpace hz
    have hzt : (Z : Set E) ⊆ χ.target := fun _ hy ↦ (OpenBallCover.cover_subset W (t 0) (hy 0)).1
    let := OpenChartDomains.preimage_contractible χ Z hzt

    let := hi (OpenChartDomains.preimage χ Z) inferInstance
    intro q
    exact P.on_contractible hc hd A D hf _ q
  have hb : Z=⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp hz)
  rw [hb,OpenChartDomains.preimage_bot]
  let : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
  let : IsEmpty ↥(pre φ ⊥) := ⟨fun x ↦ x.property⟩
  intro q
  exact P.on_empty hc hd A D hf _ q

theorem iso_open (W : Opens M) : P.IsoOn hc hd A D hf W := by
  let U : M → Opens M := fun x ↦ W ⊓ ⟨(chartAt E x).source,(chartAt E x).open_source⟩
  have hU : ambient U=W := le_antisymm (iSup_le fun _ ↦ inf_le_left)
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨x,hx,mem_chart_source E x⟩)
  rw [← hU]
  exact P.iso_cover hc hd A D hf U (fun _ t ↦ P.iso_chart hc hd A D hf hi
    (chartAt E (t 0)) _ (fun _ h ↦ (h 0).2))

end Along

end ANNS.FlatMaps
