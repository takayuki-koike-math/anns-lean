module

public import ANNS.ChapterIII.LocalBlowLength
public import ANNS.ChapterIII.LocalCrossingImage

/-! # ANNS III.2.71–72. Composition, elementary stages and desingularizing the new source -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1010000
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

theorem ModificationByCenters.compose (a : ModificationByCenters π W)
    (b : ModificationByCenters ψ (π.val.base ⁻¹' W)) :
    ModificationByCenters (ψ ≫ π) W := by
  have p := b.modification.comp a.modification a.modification.analytic
    a.modification.downstairs Subset.rfl Subset.rfl
  refine ⟨p,?_⟩
  intro K k
  obtain ⟨n,u⟩ := a.factored K k
  obtain ⟨m,v⟩ := b.factored _ (a.modification.proper.isCompact_preimage k)
  exact ⟨n+m,u.compose v p⟩

theorem ModificationByCenters.trans (a : ModificationByCenters π W)
    (b : ModificationByCenters ψ X) (hw : W ⊆ Z) (hx : X ⊆ π.val.base ⁻¹' Z)
    (h : AnalyticSubset R Z) (hd : Dense Zᶜ) :
    ModificationByCenters (ψ ≫ π) Z := by
  have p := a.enlarge hw h hd
  exact p.compose (b.enlarge hx (analytic_preimage h π) p.modification.dense)

theorem ModificationByCenters.finish (a : ModificationByCenters π (singular R))
    (b : Smoothing ψ) : Smoothing (ψ ≫ π) := by
  have w : singular G ⊆ π.val.base ⁻¹' singular R :=
    Monomial.LocalCrossing.singular_above a.modification Subset.rfl
  exact ⟨a.trans b.toModificationByCenters Subset.rfl w a.modification.analytic
    a.modification.downstairs,b.smooth⟩

theorem ModificationByCenters.finite (a : Over π W) (s : Steps π W n) :
    ModificationByCenters π W :=
  ⟨a,of_steps a s⟩

theorem ModificationByCenters.identity (h : IsComplexSpace R) (r : Reduced R)
    (w : AnalyticSubset R W) (hd : Dense Wᶜ) : ModificationByCenters (𝟙 R) W := by
  have t := Steps.identity h r W
  exact .finite (t.over w hd) t

theorem ModificationByCenters.one (u : Stage π Z) (c : Z ⊆ W)
    (w : AnalyticSubset R W) (hd : Dense Wᶜ) : ModificationByCenters π W := by
  have t := Steps.single u c
  exact .finite (t.over w hd) t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
