module

public import ANNS.ChapterIII.LocalSliceMultiplicity

/-! # ANNS III.2.103. Restrict the sum of sheet values to the support of a local test -/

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

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}


variable (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ} {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem Cuts.summation (hu : Cuts h P U u) (hy : Clean h a q (proj β) P y)
    (φ : Bidegree.Test (region ⟨n,a.coord q⟩ U)) {b : ℂ}
    (hb : HasSum (slicesOf h a P.val q (proj β) φ y) b) :
    HasSum (fun t ↦ (OneVariable.multiplicity ((u ∘ (a.coord q).symm) ∘ slice β y) t : ℂ)
      * φ (slice β y t)) b := by
  let w := (u ∘ (a.coord q).symm) ∘ slice β y
  let g := fun t ↦ (OneVariable.multiplicity w t : ℂ) * φ (slice β y t)
  let l (z : Function.support g) := (a.coord q).symm (slice β y z.val)
  have hl (z : Function.support g) : slice β y z.val ∈ region ⟨n,a.coord q⟩ U :=
    φ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul z.property))
  have he (z : Function.support g) : a.coord q (l z) = slice β y z.val :=
    (a.coord q).right_inv (hl z).1
  apply (hasSum_iff_hasSum_of_ne_zero_bij (f := slicesOf h a P.val q (proj β) φ y)
    (g := g) l ?_ ?_ ?_).mp hb
  · intro z z' hzz
    apply Subtype.ext
    have e := congrArg (fun r ↦ (β (a.coord q r)).1) hzz
    simpa only [he,slice_fst] using e
  · intro x hx
    obtain ⟨⟨_,hm⟩,hv,hn⟩ := row_mem hx
    have ht := slice_of_base β (show base (proj β) (a.coord q x) = y from hv)
    have hs : (a.coord q).symm (a.coord q x) ∈ U :=
      (φ.tsupport_subset (subset_tsupport _ (show φ (a.coord q x) ≠ 0 from hn))).2
    rw [(a.coord q).left_inv hm] at hs
    have hg : (β (a.coord q x)).1 ∈ Function.support g :=
      fun e ↦ hx ((hu.on_line β hy hm hs ht.symm φ).2.trans e)
    refine ⟨⟨_,hg⟩,?_⟩
    change (a.coord q).symm (slice β y (β (a.coord q x)).1) = _
    rw [ht,(a.coord q).left_inv hm]
  exact fun z ↦ (hu.on_line β hy ((a.coord q).map_target (hl z).1) (hl z).2 (he z) φ).2

theorem Cuts.slice_integral (hu : Cuts h P U u) (ht : IsIntegral h a C K P.val (n-1) T₀)
    (φ : Bidegree.Test (region ⟨n,a.coord q⟩ U))
    {g : Test h a C K ((n-1)*2)} (hg : Horizontal h a C K q (proj β) φ g) :
    T₀ g = ∫ y,OneVariable.sumDirac ((u ∘ (a.coord q).symm) ∘ slice β y) (φ ∘ slice β y) := by
  obtain ⟨v,_,hh,he⟩ := ht.slices hg
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [hh,clean_ae ht q (proj β)] with y hs hy
  exact (hu.summation β hy φ hs).tsum_eq.symm

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
