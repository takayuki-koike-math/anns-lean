module

public import ANNS.ChapterIII.ClosedCurrentLimits
public import ANNS.ChapterIII.CurrentDomination

/-! # ANNS III.2.103. Global closed positive (1,1)-currents on the Chapter I test space -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

abbrev FormTest := Test h a C K ((n-1)*2)
abbrev Current := StrongDual ℂ (FormTest h a C K)

structure Positive (T : Current h a C K) : Prop where
  closed : Closed h a C K ((n-1)*2) T
  pure : PureCurrent h a C K 1 1 ((n-1)*2) T
  positive : PositiveCurrent h a C K (n-1) T

variable {h a C K} {U₀ V₀ : Current h a C K}

theorem positive_integral (hn : 0 < n) (hi : IsIntegral h a C K A (n-1) U₀) :
    Positive h a C K U₀ := by
  refine ⟨hi.closed,?_,hi.positive⟩
  have ht := hi.bidegree
  rwa [show n - (n-1) = 1 by omega] at ht

theorem pure_sub_smul (hu : Positive h a C K U₀) (hv : Positive h a C K V₀)
    (r : ℂ) : PureCurrent h a C K 1 1 ((n-1)*2) (U₀ - r • V₀) := by
  refine ⟨hu.pure.1,?_⟩
  intro i j hd he f hf
  rw [sub_apply,smul_apply,hu.pure.2 i j hd he f hf,hv.pure.2 i j hd he f hf,smul_zero,
    sub_zero]

theorem positive_limit {ι : Type} {l : Filter ι} [l.NeBot] {G : ι → Current h a C K}
    (he : ∀ f,Tendsto (fun i ↦ G i f) l (𝓝 (U₀ f)))
    (hc : ∀ᶠ i in l,Positive h a C K (G i)) : Positive h a C K U₀ := by
  obtain ⟨j,hj⟩ := hc.exists
  refine ⟨closed_of_tendsto he (hc.mono fun _ hi ↦ hi.closed),⟨hj.pure.1,?_⟩,?_⟩
  · intro r t hd hm f hf
    exact tendsto_nhds_unique (he f) (tendsto_const_nhds.congr'
      (hc.mono fun _ hi ↦ (hi.pure.2 r t hd hm f hf).symm))
  intro f hf
  exact ge_of_tendsto (he f) (hc.mono fun _ hi ↦ hi.positive f hf)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
