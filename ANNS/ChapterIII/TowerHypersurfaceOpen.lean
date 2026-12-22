module

public import ANNS.ChapterIII.TowerIsolatedFinite

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods
open AnalyticGeometry.Codimension

/-- A reduced hypersurface presentation can be shrunk to *any* prescribed
open part by shrinking the ambient manifold as well. -/
theorem shrink_hypersurface {c : T ⟶ L} (h : IsComplexSpace T) (hr : Reduced T)
    (b : ClosedEmbedding.Presentation c) (w : Hypersurface L (range c.val.base))
    (V : Opens T.space) :
    ∃ (G : LocRingSpC) (a : G ⟶ T), LocallyRingedSpace.IsOpenImmersion a.val ∧
      range a.val.base = (V : Set T.space) ∧ ∃ (N : LocRingSpC) (f : G ⟶ N),
        ClosedEmbedding.Presentation f ∧ Hypersurface N (range f.val.base) := by
  obtain ⟨O,ho,he⟩ := b.closed.toIsEmbedding.toIsInducing.isOpen_iff.mp V.isOpen
  let U : Opens L.space := ⟨O,ho⟩
  let j := L.inclusion U
  let F := j.val.base ⁻¹' range c.val.base
  have hf : Hypersurface (L.restrict U) F := by
    refine ⟨OpenRestriction.manifold j w.1,analytic_preimage w.2.1 j,?_⟩
    intro x hx
    rw [← codim_open j]
    exact w.2.2 _ hx
  let J := vanishing (L.restrict U) F
  have k := Reduction.canonical (example_2_31_i hf.1) hf.2.1
  have e := J.inclusion_range.trans k.1
  obtain ⟨t⟩ := Monomial.LocalCrossing.reduced_square h hr k.2.1 k.2.2.1
    b J.presentation j e
  refine ⟨J.object,t.lift,t.immersion,?_,_,_,J.presentation,?_⟩
  · rw [t.full,OpenLift.incl_range]
    exact he
  · rwa [e]

/-- A local embedding as a reduced hypersurface. -/
def HypersurfaceAt (R : LocRingSpC) (x : R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    x ∈ range i.val.base ∧ ∃ (L : LocRingSpC) (c : T ⟶ L),
      ClosedEmbedding.Presentation c ∧ Hypersurface L (range c.val.base)

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
