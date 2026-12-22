module

public import ANNS.ChapterIII.LocalBlowPrepare

/-! # ANNS III.2.71–72. The blowup of the prepared center introduces no singularities away from the exceptional pieces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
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

/-- On the open complement of W, a single blowup along Z is sufficient. -/
def SingleOff (R : LocRingSpC) (Z W : Set R.space) : Prop :=
  ∀ {T S : LocRingSpC} (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
    (∀ x, i.val.base x ∉ W) →
    ∀ {ρ : S ⟶ T}, Stage ρ (i.val.base ⁻¹' Z) → IsComplexManifold S

/-- Apply the single blowup after a modification supported on W.
Any remaining singularities must lie over W. -/
theorem SingleOff.after (u : SingleOff R Z W) (z : AnalyticSubset R Z)
    (p : Over π W) (s : Stage ψ (strict π W Z)) :
    singular N ⊆ (ψ ≫ π).val.base ⁻¹' W := by
  obtain ⟨T,i,hi,e,b⟩ := p.away
  have l : ∀ x, (i ≫ π).val.base x ∉ W := fun x => e.le ⟨x,rfl⟩
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i ψ
  have d := universal_stage D s.over s.smooth (RegularCenter.universal s)
  rw [strict_off z i l] at d
  have a := u (i ≫ π) l d
  intro x hx
  by_contra v
  obtain ⟨y,rfl⟩ := D.above (x := x) (e.ge v)
  obtain ⟨n,t⟩ := a.chart y
  exact hx ⟨n,t.open_image D.lift⟩

theorem SingleOff.step (u : SingleOff R Z W) (z : AnalyticSubset R Z)
    (d : Dense Zᶜ) (c : W ⊆ Z) (m : ModificationByCenters π W)
    (s : Smooth G (strict π W Z)) :
    ∃ (N : LocRingSpC) (ψ : N ⟶ G), Stage ψ (strict π W Z) ∧
      ModificationByCenters (ψ ≫ π) Z ∧ singular N ⊆ (ψ ≫ π).val.base ⁻¹' W := by
  have p := m.modification
  have l := strict_subset π W (analytic_closed z)
  have q : Dense (strict π W Z)ᶜ :=
    (p.dense_preimage d).mono (compl_subset_compl.mpr l)
  obtain ⟨N,ψ,t,_⟩ := StrictBlowup.Gluing.stage p.source p.sourceReduced s q
  have a := ModificationByCenters.one t Subset.rfl s.1 q
  exact ⟨N,ψ,t,m.trans a c l z d,u.after z p t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
