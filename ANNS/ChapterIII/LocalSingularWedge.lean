module

public import ANNS.ChapterIII.IntrinsicIntegrability

/-! # ANNS III.2.100. A local realization of the closed positive restriction around each point of the manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Family p n}
    {T : Field (Current D) n}

open Atlas.Potential
variable {s b} {P P' : Data h.chart.atlas} {w w' : R.space} {L O : Opens R.space}
    {t : Source R A} {c : t.smooth.chart.atlas.Pure p}

structure WedgePatch (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)
    (T₀ : StrongDual ℂ (Test h a C K (p*2))) (P : Data h.chart.atlas) (x : R.space) where
  domain : Opens R.space
  center : x ∈ domain
  source : (domain : Set R.space) ⊆ (a.coord x).source
  sub : domain ≤ P.domain x
  form : Field (Current (patchRegion h a x domain)) n
  positive : ClosedRestriction p form
  formula : ∃ U, IsWedge h a C K x T₀ U (patchRegion h a x domain)
    (P.function x ∘ (a.coord x).symm) form

theorem patch_on_manifold (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (hx : x ∈ (a.coord x).source) (hz : a.coord x x ∈ Ω)
    (hi : Ω ≤ patchRegion h a x L) :
    ∃ O : Opens R.space,x ∈ O ∧ (O : Set R.space) ⊆ (a.coord x).source ∧
      O ≤ L ∧ patchRegion h a x O = Ω := by
  let e := a.coord x
  have hs : (Ω : Set (H n)) ⊆ e.target := fun _ hw ↦ (hi hw).1
  let O : Opens R.space := ⟨e.symm '' (Ω : Set (H n)),
    e.symm.isOpen_image_of_subset_source Ω.isOpen hs⟩
  refine ⟨O,⟨_,hz,e.left_inv hx⟩,?_,?_,?_⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact e.map_target (hs hz')
  · rintro _ ⟨z,hz',rfl⟩
    exact (hi hz').2
  ext z
  change z ∈ e.target ∩ e.symm ⁻¹' (O : Set R.space) ↔ z ∈ Ω
  refine ⟨?_,fun hm ↦ ⟨hs hm,_,hm,rfl⟩⟩
  rintro ⟨hm,w,hw,he⟩
  exact e.symm.injOn (hs hw) hm he ▸ hw

theorem AlongAt.patch (h₀ : IsIntegral h a C K A p T₀) (hp : 0 < p)
    (hx : s.AlongAt h a b P x) : Nonempty (WedgePatch h a C K T₀ P x) := by
  obtain ⟨L,hl,hi,_,hm⟩ := hx.representative rfl (a.mem x) (P.center x) s b
  have hu := ((P.valid x).mono hi).local (a.admitted x)
  have hz : a.coord x x ∈ patchRegion h a x L :=
    Atlas.mem_coords (a := ⟨n,a.coord x⟩) (a.mem x) hl
  obtain ⟨V,Ω,hz',hi',hv,_,_,_,⟨S,hS,_⟩,hpos⟩ :=
    s.singular_2_100 h a b C K x h₀ hp hm hu.psh hz hz.1
  obtain ⟨O,ho,hs,ht,rfl⟩ := patch_on_manifold h a (a.mem x) hz' (hi'.trans hv)
  exact ⟨O,ho,hs,ht.trans hi,S,hpos S hS,V,hS⟩

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
