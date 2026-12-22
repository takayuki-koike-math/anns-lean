module

public import ANNS.ChapterIII.LocalBlowLabelLink
public import ANNS.ChapterIII.LocalBlowCompleteParts

/-! # ANNS III.2.71–72. One resolution with no uniform bound on the number of towers per part -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1440000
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

open Branches IdentityGluing.Neighbourhoods
variable {Y H : Set R.space}

namespace Labels
variable (e : Labels R W) (h : IsComplexSpace R) (hr : Reduced R)
    (a : CompactAnalyticParts R W)

/-- Each step uses the previous step's actual source as its target. -/
def run : ∀ n, e.State n
  | 0 => e.start h hr
  | n+1 => (run n).next a

def link (n : ℕ) : (e.run h hr a n).Link (e.run h hr a (n+1)) :=
  (e.run h hr a n).transition a

def chain : Stabilizing (singular R) where
  space n := (e.run h hr a n).obj
  map n := (e.run h hr a n).map
  edge n := (e.link h hr a n).edge
  initial n := (e.run h hr a n).modif
  next n := (e.link h hr a n).factor
  region := e.region
  increases := e.grows
  covers := e.reaches
  outside n := by
    let p := e.run h hr a n
    have b := (e.link h hr a n).steps.modification p.analytic p.dense
    exact ⟨p.support,b.modification,p.outside⟩

def order : Ordered (e.chain h hr a) where
  start := identity_over h hr
  length := e.bound
  support n := (e.run h hr a n).support
  subset n := (e.run h hr a n).subset
  outside n := (e.run h hr a n).outside
  analytic n := (e.run h hr a n).analytic
  steps n := (e.link h hr a n).steps

include e h hr a in
theorem resolve : OrderedResolution R :=
  (e.order h hr a).resolve a fun n => (e.run h hr a n).cleared

include e h hr a in
theorem complete :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (t : Completion π (singular R)),
      IsComplexManifold G ∧ IsProperMap π.val.base ∧ IsoOver π (smoothOpen R) ∧
      OnOpens π (singular R) ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) → (t.stages U).Finite := by
  obtain ⟨G,π,t,b,q,f,u⟩ := (e.resolve h hr a).complete
  exact ⟨G,π,t,b.smooth,b.modification.proper,q,f,u⟩

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
