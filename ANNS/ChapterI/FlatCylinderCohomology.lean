module

public import ANNS.ChapterI.FlatProductEquivalence
public import ANNS.ChapterI.ManifoldCylinderCohomology

/-! # I.8.42. The ordinary cylinder comparison of I.8.46 for all flat bundles. -/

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

attribute [local instance] charts smooth

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,ℝ × E)

variable {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)]

variable (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E:=E) (Fin r → ℂ) (c.NativeFiber (F:=Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E:=ℝ × E) (Fin r → ℂ)
      ((c.pullback (projection T M)).NativeFiber (F:=Fin r → ℂ) (c.pullback_isFlat _ hc)))

/-- Projection induces an isomorphism. This works both on the open interval
and on the entire real line. -/
def cylinderEquiv (p : ℕ) : Cohomology c hc A ⊤ p ≃ₗ[ℂ]
    Cohomology (c.pullback (projection T M)) (c.pullback_isFlat _ hc) D ⊤ p :=
  productEquiv (canonical c hc (projection T M)) hc (c.pullback_isFlat _ hc) A D p

theorem cylinder_apply (p : ℕ) (x : Cohomology c hc A ⊤ p) :
    cylinderEquiv c hc A D p x =
      (canonical c hc (projection T M)).onTop hc (c.pullback_isFlat _ hc) A D smooth_snd p x :=
  rfl

theorem cylinder_inverse (a : T) (p : ℕ)
    (x : Cohomology (c.pullback (projection T M)) (c.pullback_isFlat _ hc) D ⊤ p) :
    (cylinderEquiv c hc A D p).symm x =
      (reverse (canonical c hc (projection T M)) (s:=slice M a) (fun _ ↦ rfl)
        (slice M a).continuous).onTop (c.pullback_isFlat _ hc) hc D A (smooth_slice a) p x :=
  productEquiv_symm _ _ _ _ _ a p x

theorem interval_contractible : ContractibleSpace ManifoldCylinder.Interval :=
  (convex_Ioo (0:ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)

end ANNS.FlatMaps
