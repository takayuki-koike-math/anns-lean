module

public import ANNS.ChapterIII.TransverseSlices
public import ANNS.ChapterIII.GermParameterChart

/-! # ANNS III.2.99. Actual centered germs of local sections and vanishing along a subset -/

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

variable {h a} {q : R.space}

def Reads (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q x : R.space)
    (e : LocalRing R x ≃+* HolGerm (H n)) : Prop :=
  ∀ {V : Opens R.space} (hx : x ∈ V) (s : Sections R.space V) (f : R.space → ℂ),
    (∀ p : V,R.value p s = f p.val) →
    ∃ ha : AnalyticAt ℂ (f ∘ (a.coord q).symm) (a.coord q x),
      e (germAt R hx s) = Oka.germAt (f ∘ (a.coord q).symm) (a.coord q x) ha

theorem in_chart (hx : x ∈ (a.coord q).source) : ∃ e,Reads h a q x e := by
  obtain ⟨z,rfl⟩ : ∃ z : domain h a q,(param h a q).val.base z = x :=
    ⟨⟨a.coord q x,(a.coord q).map_source hx⟩,(a.coord q).left_inv hx⟩
  refine ⟨(openStalk (param h a q) z).trans (center z),?_⟩
  intro V hv s f he
  have hq : a.coord q ((param h a q).val.base z) = z.val := (a.coord q).right_inv z.property
  rw [hq]
  exact in_param z hv s f he

theorem Reads.represent {e : LocalRing R x ≃+* HolGerm (H n)} (he : Reads h a q x e)
    (hx : x ∈ (a.coord q).source) {u : LocalRing R x} (hu : u ∈ (vanishing R A).atPoint x) :
    ∃ (f : H n → ℂ) (hf : AnalyticAt ℂ f (a.coord q x)),
      e u = Oka.germAt f (a.coord q x) hf ∧
        ∀ᶠ y in 𝓝 x,y ∈ A → f (a.coord q y) = 0 := by
  obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq u
  let g (y : R.space) := if hy : y ∈ V then R.value (U := V) ⟨y,hy⟩ s else 0
  obtain ⟨hf,hg⟩ := he hv s g (fun p ↦ by simp only [g,dite_eq_left p.property])
  refine ⟨_,hf,hg,?_⟩
  filter_upwards [(vanishing_germ hv s).mp hu,V.isOpen.mem_nhds hv,
    (a.coord q).open_source.mem_nhds hx] with y hy hv' hx' hy'
  rw [Function.comp_apply,(a.coord q).left_inv hx']
  unfold g
  split
  · exact hy hv' hy'
  rfl

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
