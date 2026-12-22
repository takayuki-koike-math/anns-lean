module

public import ANNS.ChapterIII.LocalBlowSeriesFinite

/-! # ANNS III.2.71–72. Preparing and blowing up an analytic center that is smooth off the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1120000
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

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing
open Depth
variable {C : Set R.space} {x : R.space} {y : T.space}

/-- Resolution supported on Z using at most n+1 successive towers. -/
def ResolvedIn (R : LocRingSpC) (Z : Set R.space) (n : ℕ) : Prop :=
  ∃ (G : LocRingSpC) (π : G ⟶ R), Nonempty (Series π Z n) ∧ IsComplexManifold G

theorem ResolvedIn.smoothing (a : ResolvedIn R (singular R) n)
    (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π := by
  obtain ⟨G,π,⟨t⟩,g⟩ := a
  exact ⟨G,π,t.smoothing h hr g⟩

theorem ResolvedIn.complete (a : ResolvedIn R (singular R) n)
    (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (t : Series π (singular R) n),
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      OnOpens π (singular R) ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) → (t.activeStages U).Finite := by
  obtain ⟨G,π,⟨t⟩,g⟩ := a
  exact ⟨G,π,t,g,t.complete h hr g⟩

theorem Split.last (a : Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (d : Dense Zᶜ) (c : W ⊆ Z) (v : singular R ⊆ W) : ResolvedIn R Z 0 := by
  obtain ⟨G,π,b,g⟩ := a.finish h hr w (d.mono (compl_subset_compl.mpr c)) v
  obtain ⟨t⟩ := a.tower b
  exact ⟨G,π,⟨.one (widenTower t c)⟩,g⟩

/-- Resolve one more center which is smooth off W. Its preparation
takes one tower. The blowup itself is absorbed by the continuation. -/
theorem Split.advance (a : Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (c : W ⊆ Z)
    (z : AnalyticSubset R Z) (d : Dense Zᶜ) (l : C ⊆ Z)
    (u : AnalyticSubset R C) (s : SmoothOutside R C W)
    (next : ∀ {G N : LocRingSpC} {π : G ⟶ R} {ψ : N ⟶ G},
      Over π W → Stage ψ (strict π W C) → Over (ψ ≫ π) Z →
      Split N ((ψ ≫ π).val.base ⁻¹' W) → ResolvedIn N ((ψ ≫ π).val.base ⁻¹' Z) n) :
    ResolvedIn R Z (n+1) := by
  obtain ⟨G,π,b,g⟩ := a.prepare_all h hr w (d.mono (compl_subset_compl.mpr c)) u s
  have p := b.modification
  have v : strict π W C ⊆ π.val.base ⁻¹' Z :=
    (strict_subset π W (analytic_closed u)).trans (preimage_mono l)
  have q : Dense (strict π W C)ᶜ := (p.dense_preimage d).mono (compl_subset_compl.mpr v)
  obtain ⟨N,ψ,t,_⟩ := StrictBlowup.Gluing.stage p.source p.sourceReduced g q
  have m := t.over.comp p z d c v
  obtain ⟨Q,f,⟨r⟩,k⟩ := next p t m (a.pull h m.proper)
  exact ⟨Q,_,Series.after_stage (a.tower b).some t r c v,k⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
