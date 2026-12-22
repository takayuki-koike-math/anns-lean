module

public import ANNS.ChapterIII.LocalBlowTowerSum
public import ANNS.ChapterIII.LocalBlowComponents

/-! # ANNS III.2.71–72. Natural ordering is equivalent to local factorization over compact support components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 924000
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
variable {H : Parallel.Family ι G}

/-- A finite factorization on each relatively compact open can be made
globally sequential if the support splits into compact pieces. -/
theorem Split.tower (a : Split R W) (b : ModificationByCenters π W) :
    Nonempty (Tower π W) := by
  obtain ⟨ι,c,F,p⟩ := a
  apply p.tower b.modification
  intro j S ρ D
  let _ := p.opened j
  obtain ⟨n,v⟩ := (b.factored.pull D).compact (p.compact j)
  obtain ⟨t,_⟩ := Prefix.of_steps v
  exact ⟨t⟩

theorem Split.tower_iff (a : Split R W) (h : Over π W) :
    Nonempty (Tower π W) ↔ OnOpens π W :=
  ⟨fun ⟨t⟩ => (of_tower t).on_opens,fun f => a.tower ⟨h,(factored_any_iff h).mpr f⟩⟩

theorem tower_iff_compact_components (h : Over π W)
    (k : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) :
    Nonempty (Tower π W) ↔ OnOpens π W :=
  (Split.of_components h.target h.analytic k).tower_iff h

/-- A smoothing which cannot have a tower has a noncompact connected
component of the singular set. -/
theorem Smoothing.noncompact_component (a : Smoothing π)
    (v : ¬ Nonempty (Tower π (singular R))) :
    ∃ x ∈ singular R, ¬ IsCompact (connectedComponentIn (singular R) x) := by
  by_contra! h
  exact v ((tower_iff_compact_components a.modification h).mpr a.factored.on_opens)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
