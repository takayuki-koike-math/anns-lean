module

public import ANNS.ChapterIII.IdentityComposition

/-! # ANNS III.2.71–72. Identity extension of a finite sequence, with its length preserved -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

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

theorem extend_steps (a : Steps ρ A n) :
    ∀ {R : LocRingSpC} {W : Set R.space} (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val],
    IsComplexSpace R → Reduced R → AnalyticSubset R W → Dense Wᶜ →
    W ⊆ range i.val.base → SmoothOff R W → A ⊆ i.val.base ⁻¹' W →
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧ Nonempty (Square i ρ π) := by
  induction a with
  | iso m =>
    intro R W i hi h hr _ _ _ _ _
    exact ⟨R,𝟙 R,Steps.identity h hr W,Square.over_id i m⟩
  | single b hz =>
    intro R W i hi h hr hw _ hs ho ha
    exact extend_stage b i h hr hw hs ho (hz.trans ha)
  | @comp T S C ρ τ A m n f g hf hg =>
    intro R W i hi h hr hw hd hs ho ha
    obtain ⟨G,π,hπ,⟨D⟩⟩ := hf i h hr hw hd hs ho ha
    have k := hπ.over hw hd
    have hA : ρ.val.base ⁻¹' A ⊆ D.lift.val.base ⁻¹' (π.val.base ⁻¹' W) := by
      rw [← D.compare_set]
      exact preimage_mono ha
    obtain ⟨L,σ,hσ,⟨E⟩⟩ := hg D.lift k.source k.sourceReduced
      (analytic_preimage hw π) k.dense (D.above_support hs) (smooth_preimage k ho) hA
    exact ⟨L,σ ≫ π,hπ.comp hσ,⟨D.compose E⟩⟩

theorem extend_smooth_steps (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hw : AnalyticSubset R W) (hd : Dense Wᶜ)
    (hs : W ⊆ range i.val.base) (a : Steps ρ (i.val.base ⁻¹' W) n)
    (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧ IsComplexManifold G ∧
      Nonempty (Square i ρ π) := by
  obtain ⟨G,π,g,⟨D⟩⟩ := extend_steps a i (example_2_31_i h) (Components.manifold_reduced h)
    hw hd hs (smooth_off h W) subset_rfl
  exact ⟨G,π,g,D.manifold (g.over hw hd) hs (smooth_off h W) k,⟨D⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
