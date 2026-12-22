module

public import ANNS.ChapterIII.PrincipalDiscreteRadical
public import ANNS.ChapterIII.IdentityLocalResolution

/-! # ANNS III.2.71–72. Extending the steps before the first smooth intermediate space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings

/-- Extending the sequence requires no smoothness of the ambient complement.
This holds for isomorphisms and the stages given by the universal property. -/
def Extensible (ρ : S ⟶ T) (A : Set T.space) (n : ℕ) : Prop :=
  ∀ {R : LocRingSpC} {W : Set R.space} (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val],
    IsComplexSpace R → Reduced R → AnalyticSubset R W → Dense Wᶜ →
    W ⊆ range i.val.base → A ⊆ i.val.base ⁻¹' W →
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧ Nonempty (Square i ρ π)

theorem Extensible.iso (m : Over ρ ∅) : Extensible ρ A 0 := by
  intro R W i hi h hr _ _ _ _
  exact ⟨R,𝟙 R,Steps.identity h hr W,Square.over_id i m⟩

theorem Extensible.identity (h : IsComplexManifold T) :
    Extensible (𝟙 T) A 0 :=
  Extensible.iso (identity_over (example_2_31_i h) (Components.manifold_reduced h))

theorem Extensible.center {B : Set T.space} (h : Over ρ B) (s : Smooth T B)
    (d : BlowsUp (vanishing T B) ρ) (hb : B ⊆ A) : Extensible ρ A 1 := by
  intro R W i hi k hr hw _ hs ha
  obtain ⟨G,π,g,D⟩ := extend_center i k hr hw hs (hb.trans ha) h s d
  exact ⟨G,π,.single g (image_subset_iff.mpr (hb.trans ha)),D⟩

theorem Extensible.comp (a : Extensible ρ A n)
    (e : Extensible τ (ρ.val.base ⁻¹' A) m) : Extensible (τ ≫ ρ) A (n+m) := by
  intro R W i hi h hr hw hd hs ha
  obtain ⟨G,π,g,⟨D⟩⟩ := a i h hr hw hd hs ha
  have k := g.over hw hd
  have hA : ρ.val.base ⁻¹' A ⊆ D.lift.val.base ⁻¹' (π.val.base ⁻¹' W) := by
    rw [← D.compare_set]
    exact preimage_mono ha
  obtain ⟨L,σ,hσ,⟨E⟩⟩ := e D.lift k.source k.sourceReduced
    (analytic_preimage hw π) k.dense (D.above_support hs) hA
  exact ⟨L,σ ≫ π,g.comp hσ,⟨D.compose E⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
