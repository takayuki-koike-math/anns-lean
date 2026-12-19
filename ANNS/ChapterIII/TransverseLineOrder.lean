module

public import ANNS.ChapterIII.SliceSplitting

/-! # ANNS III.2.99. A transverse vertical line has order one against a reduced local equation -/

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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

variable (β : H n ≃L[ℂ] ℂ × H p)

variable {h a} {q : R.space}

theorem kills_tangent {u : H p} {G : H p → H n} (ha : AnalyticAt ℂ G u)
    (hG : G u = a.coord q x) (hx : x ∈ (a.coord q).source)
    (hr : ∀ᶠ v in 𝓝 u,∃ r ∈ A ∩ (a.coord q).source,a.coord q r = G v)
    {f : H n → ℂ} (hf : AnalyticAt ℂ f (a.coord q x))
    (hv : ∀ᶠ r in 𝓝 x,r ∈ A → f (a.coord q r) = 0) :
    (fderiv ℂ f (a.coord q x)).comp (fderiv ℂ G u) = 0 := by
  have ht : Tendsto ((a.coord q).symm ∘ G) (𝓝 u) (𝓝 x) :=
    ((a.coord q).tendsto_symm hx).comp (hG ▸ ha.continuousAt.tendsto)
  have he : f ∘ G =ᶠ[𝓝 u] 0 := by
    filter_upwards [hr,ht.eventually hv] with v ⟨r,⟨hr,hs⟩,he⟩ hv'
    rw [Function.comp_apply,← he,(a.coord q).left_inv hs] at hv'
    rw [Function.comp_apply,← he,hv' hr]
    rfl
  rw [← hG] at hf ⊢
  rw [← fderiv_comp u hf.differentiableAt ha.differentiableAt,he.fderiv_eq]
  exact fderiv_const_apply _

theorem radial_transverse (ha : Codimension.Hypersurface R A)
    (hx : x ∈ (a.coord q).source) (hr : x ∈ regularPart R A)
    (ht : Transverse h a q (proj β) A x) {u : LocalRing R x}
    (hu : (vanishing R A).atPoint x = Ideal.span {u})
    {e : LocalRing R x ≃+* HolGerm (H n)} (he : Reads h a q x e) :
    radial (e u) (dir β) = 1 := by
  obtain ⟨f,hf,hg,hv⟩ := he.represent hx (show u ∈ (vanishing R A).atPoint x by
    rw [hu];exact Ideal.mem_span_singleton_self _)
  have ho := derivative_one hf (by rw [← hg,pointOrder_equiv,smooth_order ha hr hu])
  obtain ⟨z,G,hG,hx',hi,hd⟩ := ht
  rw [hg,radial_one]
  exact ⟨ho.1,complementary β _ hd _ ho.2 (kills_tangent (h := h) hG hx' hx hi hf hv)⟩

theorem order_on_slice (f : H n → ℂ) (y : Model p) (t : ℂ) (hf : AnalyticAt ℂ f (slice β y t)) :
    radial (Oka.germAt f (slice β y t) hf) (dir β) =
      analyticOrderAt (f ∘ slice β y) t := by
  rw [Oka.germAt,radial_fun]
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ z+t) 0 := analyticAt_id.add analyticAt_const
  have hd : deriv (fun z : ℂ ↦ z+t) 0 ≠ 0 :=
    ((hasDerivAt_id' (0:ℂ)).add_const t).deriv ▸ one_ne_zero
  convert analyticOrderAt_comp_of_deriv_ne_zero (f := f ∘ slice β y) hg hd using 2
  · funext z
    simp [ray,slice_add]
  simp

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
