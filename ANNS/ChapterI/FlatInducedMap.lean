module

public import ANNS.ChapterI.FlatPullDifferential
public import ANNS.ChapterI.NativeOpenFlatRestriction

/-! # I.8.42. The induced linear map on twisted de Rham cohomology. -/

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

variable (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    {U : Opens M} {V : Opens N} (h : MapsTo f V U)

open NativeOpenFlat NonnegativeCohomology

def induced (p : ℕ) : NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ] NativeOpenFlat.Cohomology d hd D V p :=
  cohomologyMap (NativeOpenFlat.d c hc A U) (d_square c hc A U)
    (NativeOpenFlat.d d hd D V) (d_square d hd D V)
    (P.pull hc hd A D hf h) (P.pull_d hc hd A D hf h) p

theorem induced_class (α : cycles (NativeOpenFlat.d c hc A U) p) :
    P.induced hc hd A D hf h p (classOf _ (d_square c hc A U) p α)=
      classOf _ (d_square d hd D V) p
        (cyclesMap _ _ (P.pull hc hd A D hf h) (P.pull_d hc hd A D hf h) p α) := rfl

theorem induced_restrict {U' : Opens M} {V' : Opens N} (h' : MapsTo f V' U')
    (i : U' ≤ U) (j : V' ≤ V) (p : ℕ) (x : NativeOpenFlat.Cohomology c hc A U p) :
    cohomologyRestriction d hd D V' V j p (P.induced hc hd A D hf h p x)=
      P.induced hc hd A D hf h' p (cohomologyRestriction c hc A U' U i p x) := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact P.pull_restrict hc hd A D hf h h' i j α.val

end Along

end ANNS.FlatMaps
