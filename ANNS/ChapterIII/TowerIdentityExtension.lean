module

public import ANNS.ChapterIII.TowerIdentitySequence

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

/-- Extend a locally finite tower by the identity, without a compactness or length bound. -/
theorem extend_locally_finite (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W) (hd : Dense Wᶜ)
    (hs : W ⊆ range i.val.base) (u : Tower ρ (i.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Nonempty (Square i ρ π) ∧ Nonempty (Tower π W) := by
  have hd' : Dense (i.val.base ⁻¹' W)ᶜ := dense_open i hd
  have hw' := analytic_preimage hw i
  let b := R.inclusion (outside hw)
  have hb : range b.val.base = Wᶜ := OpenLift.incl_range _ _
  let D := (Extend.exists_patch (i := i) hb (u.modification hw' hd')).some
  let P := fun n => (Extend.exists_patch (i := i) hb (u.initial_over hw' hd' n)).some
  exact ⟨D.obj,D.map,⟨D.inner⟩,
    Extend.sequence hw hd hs hb (cover_complement i hw hs) u D P h hr⟩

/-- It suffices to resolve any open neighbourhood of the singular locus. The
exceptional divisor remains simple normal crossings on the extended space. -/
theorem resolve_neighbourhood (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (b : Parallel.Resolvable T) : Parallel.Resolved R := by
  apply Parallel.Resolvable.complete _ h hr
  obtain ⟨S,ρ,a,t⟩ := b
  rw [← SingularLocus.preimage_open i] at a t
  have hw := SingularLocus.analytic h
  have hd := dense_outside h hr
  obtain ⟨G,π,⟨D⟩,⟨u⟩⟩ := extend_locally_finite i h hr hw hd hs t.some
  have k := D.manifold (u.modification hw hd) hs (singular_smooth_off R) a.1.1.1
  exact ⟨G,π,D.simple k hw hs a,⟨u⟩⟩

theorem neighbourhood_iff (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base) :
    Parallel.Resolved R ↔ Parallel.Resolved T :=
  ⟨fun a => a.pull i, fun b => resolve_neighbourhood i h hr hs b.witness⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
