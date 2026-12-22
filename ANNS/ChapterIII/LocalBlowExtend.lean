module

public import ANNS.ChapterIII.LocalBlowComposition
public import ANNS.ChapterIII.SmoothStagePoint

/-! # ANNS III.2.71–72. Identity extension through a possibly singular complement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

/-- Extension by the identity works with singularities outside W.
Use universality even for the two point-blowup constructors. -/
theorem extend_any (s : Steps ρ A n) :
    ∀ {R : LocRingSpC} {W : Set R.space} (i : T ⟶ R)
      [LocallyRingedSpace.IsOpenImmersion i.val],
      IsComplexSpace R → Reduced R → AnalyticSubset R W → Dense Wᶜ →
      W ⊆ range i.val.base → A ⊆ i.val.base ⁻¹' W →
      ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π W n ∧ Nonempty (Square i ρ π) := by
  induction s with
  | iso m =>
    intro R W i hi h hr _ _ _ _
    exact ⟨R,𝟙 R,Steps.identity h hr W,Square.over_id i m⟩
  | single b hz =>
    intro R W i hi h hr w _ c e
    obtain ⟨G,π,v,E⟩ := extend_center i h hr w c (hz.trans e) b.over b.smooth
      (RegularCenter.universal b)
    exact ⟨G,π,.single v (image_subset_iff.mpr (hz.trans e)),E⟩
  | @comp T S L ρ τ A m n _ _ u v =>
    intro R W i hi h hr w d c e
    obtain ⟨G,π,f,⟨D⟩⟩ := u i h hr w d c e
    have a := f.over w d
    have l : ρ.val.base ⁻¹' A ⊆ D.lift.val.base ⁻¹' (π.val.base ⁻¹' W) := by
      rw [← D.compare_set]
      exact preimage_mono e
    obtain ⟨N,ψ,g,⟨E⟩⟩ := v D.lift a.source a.sourceReduced (analytic_preimage w π) a.dense
      (D.above_support c) l
    exact ⟨N,ψ ≫ π,f.comp g,⟨D.compose E⟩⟩

theorem extend_prescribed [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (a : Over π W) (c : W ⊆ range i.val.base)
    (s : Steps ρ (i.val.base ⁻¹' W) n) : Steps π W n := by
  obtain ⟨L,f,t,⟨E⟩⟩ := extend_any s i a.target a.targetReduced a.analytic
    a.downstairs c Subset.rfl
  have g := t.over a.analytic a.downstairs
  let X : Extension i ρ W := ⟨G,π,a,D,c⟩
  let Y : Extension i ρ W := ⟨L,f,g,E,c⟩
  have b := iso_over a.source g.source a.sourceReduced g.sourceReduced (X.compare Y)
  have e : (X.compare Y).hom ≫ f = π := X.compare_proj Y
  rw [← e]
  exact t.comp (.iso b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
