module

public import ANNS.ChapterI.FlatMapComparison
public import ANNS.ChapterI.FlatMapLeftInverse

/-! # I.8.42. Cohomological inverse and independence of sections for a smooth projection. -/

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

def onTop (p : ℕ) : Cohomology c hc A ⊤ p →ₗ[ℂ] Cohomology d hd D ⊤ p :=
  P.induced hc hd A D hf (fun _ _ ↦ trivial) p

variable [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    (hi : ∀ W : Opens M, ContractibleSpace W →
      ContractibleSpace (pre (ContinuousMap.mk f (ContMDiff.continuous hf)) W))

def topEquiv (p : ℕ) : Cohomology c hc A ⊤ p ≃ₗ[ℂ] Cohomology d hd D ⊤ p :=
  LinearEquiv.ofBijective (P.onTop hc hd A D hf p) (P.iso_open hc hd A D hf hi ⊤ p)

theorem inverse_section {s : M → N} (hs : ContMDiff J I₀ ∞ s) (he : RightInverse s f)
    (p : ℕ) (x : Cohomology d hd D ⊤ p) :
    (P.topEquiv hc hd A D hf hi p).symm x =
      (reverse P he hs.continuous).onTop hd hc D A hs p x := by
  obtain ⟨z,rfl⟩ := (P.topEquiv hc hd A D hf hi p).surjective x
  rw [LinearEquiv.symm_apply_apply]
  exact (P.induced_left hc hd A D hf hs he (U:=⊤) (V:=⊤)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) p z).symm

include hi in
theorem sections_equal {s t : M → N} (hs : ContMDiff J I₀ ∞ s) (ht : ContMDiff J I₀ ∞ t)
    (h₁ : RightInverse s f) (h₂ : RightInverse t f) (p : ℕ) :
    (reverse P h₁ hs.continuous).onTop hd hc D A hs p=
      (reverse P h₂ ht.continuous).onTop hd hc D A ht p := by
  apply LinearMap.ext
  intro x
  exact (P.inverse_section hc hd A D hf hi hs h₁ p x).symm.trans
    (P.inverse_section hc hd A D hf hi ht h₂ p x)

end Along

end ANNS.FlatMaps
