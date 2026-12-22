module

public import ANNS.ChapterIII.LocalBlowCompletion
public import ANNS.ChapterIII.LocalBlowParts

/-! # ANNS III.2.71–72. Eliminating the remaining singularities after stabilization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1230000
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
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

/-- It suffices to control the remaining singularities separately on
each of the stabilized regions. Their proper images are allowed to lie
in an arbitrary set W, which need not itself be analytic. -/
theorem Ordered.resolve {s : Stabilizing (singular R)} (o : Ordered s)
    (w : CompactAnalyticParts R W)
    (c : ∀ n, ∀ x ∈ singular (s.space n), (s.map n).val.base x ∈ s.region n →
      (s.map n).val.base x ∈ W) : OrderedResolution R := by
  obtain ⟨G,π,m,b⟩ := s.glue
  have p := m.modification
  have a := (w.pull π p.source p.target p.proper).split p.source
    (s.singular_limit b c) (SingularLocus.analytic p.source)
  obtain ⟨N,ψ,v,g⟩ := a.finish p.source p.sourceReduced (SingularLocus.analytic p.source)
    (dense_outside p.source p.sourceReduced) Subset.rfl
  have z := Monomial.LocalCrossing.singular_above p Subset.rfl
  obtain ⟨t⟩ := a.tower v
  exact ⟨N,ψ ≫ π,⟨⟨s,o,G,π,m,b,ψ,widenTower t z,rfl⟩⟩,g⟩

theorem Ordered.resolve_compact {s : Stabilizing (singular R)} (o : Ordered s)
    (k : IsCompact K)
    (c : ∀ n, ∀ x ∈ singular (s.space n), (s.map n).val.base x ∈ s.region n →
      (s.map n).val.base x ∈ K) : OrderedResolution R :=
  o.resolve (fun _ sub h _ => k.of_isClosed_subset (analytic_closed h) sub) c

/-- Discrete or relatively compact exceptional parts also suffice. -/
theorem Ordered.resolve_components {s : Stabilizing (singular R)} (o : Ordered s)
    (w : ∀ x ∈ W, IsCompact (closure (connectedComponentIn W x)))
    (c : ∀ n, ∀ x ∈ singular (s.space n), (s.map n).val.base x ∈ s.region n →
      (s.map n).val.base x ∈ W) : OrderedResolution R :=
  o.resolve (CompactAnalyticParts.of_components w) c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
