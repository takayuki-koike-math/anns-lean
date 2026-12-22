module

public import ANNS.ChapterIII.CountableSiuFamily

/-! # ANNS III.2.103. Exterior closedness of differences and weak limits, including degree zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped ComplexOrder


open ChartScalarReconstruction
open scoped Manifold

variable {h a C K} {U₀ V₀ : StrongDual ℂ (Test h a C K k)}

theorem Closed.sub_smul (hu : Closed h a C K k U₀) (hv : Closed h a C K k V₀)
    (r : ℂ) : Closed h a C K k (U₀ - r • V₀) := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    let := h.hausdorff
    let := a.charted
    let := a.real ∞
    intro d
    apply ContinuousLinearMap.ext
    intro f
    have ht := DFunLike.congr_fun (hu d) f
    have hs := DFunLike.congr_fun (hv d) f
    rw [currentD_apply,zero_apply] at ht hs
    rw [currentD_apply,sub_apply,smul_apply,
      smul_eq_mul,mul_sub,ht,mul_left_comm,hs,mul_zero,sub_zero]
    rfl

theorem closed_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {G : ι → StrongDual ℂ (Test h a C K k)}
    (he : ∀ f,Tendsto (fun i ↦ G i f) l (𝓝 (U₀ f)))
    (hc : ∀ᶠ i in l,Closed h a C K k (G i)) : Closed h a C K k U₀ := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    let := h.hausdorff
    let := a.charted
    let := a.real ∞
    intro d
    apply ContinuousLinearMap.ext
    intro f
    rw [currentD_apply,zero_apply]
    refine tendsto_nhds_unique ((he _).const_mul _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hc] with i hi
    have ht := DFunLike.congr_fun (hi d) f
    rw [currentD_apply,zero_apply] at ht
    exact ht.symm

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
