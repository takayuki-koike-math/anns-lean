module

public import ANNS.ChapterIII.LocalBlowLabels

/-! # ANNS III.2.71–72. A transition over one part preserves the remaining branch bounds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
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
variable {e : Labels R W}

namespace State
variable (p : e.State n)

def support : Set p.obj.space := (p.map.val.base ⁻¹' e.part n) ∩ singular p.obj

theorem analytic : AnalyticSubset p.obj p.support :=
  (p.future n le_rfl).support p.modif.modification.source
    (SingularLocus.analytic p.modif.modification.source)

theorem subset : p.support ⊆ p.map.val.base ⁻¹' singular R :=
  inter_subset_right.trans (LocalCrossing.singular_above p.modif.modification Subset.rfl)

theorem dense : Dense p.supportᶜ :=
  p.modif.modification.dense.mono (compl_subset_compl.mpr p.subset)

theorem outside (x) (hx : x ∈ p.support) : p.map.val.base x ∉ e.region n :=
  e.avoids hx.1

structure Link (q : e.State (n+1)) where
  edge : q.obj ⟶ p.obj
  factor : q.map = edge ≫ p.map
  steps : Series edge p.support (e.bound n)

/-- Resolve just the current part. The preimage of the previous
exceptional set still satisfies the required compactness test. -/
theorem advance (a : CompactAnalyticParts R W) :
    ∃ q : e.State (n+1), Nonempty (p.Link q) := by
  have b := p.modif.modification
  obtain ⟨G,π,t,m,u,l,_⟩ := (p.future n le_rfl).pass b.source b.sourceReduced
    (a.pull p.map b.source b.target b.proper)
  have c : ∀ x ∈ singular G, (π ≫ p.map).val.base x ∈ e.region (n+1) →
      (π ≫ p.map).val.base x ∈ W := by
    intro x hx h
    by_cases v : (π ≫ p.map).val.base x ∈ e.part n
    · exact u x hx v
    have g := (LocalCrossing.singular_off m (y := x) (fun f => v f.1)).mp hx
    apply p.cleared _ g
    apply e.mem_region.mpr
    intro j t
    rcases t.eq_or_lt with rfl|s
    · exact v
    exact e.mem_region.mp h j s
  refine ⟨⟨G,π ≫ p.map,p.modif.trans (t.modification p.analytic p.dense)
    Subset.rfl p.subset b.analytic b.downstairs,c,?_⟩,⟨⟨π,rfl,t⟩⟩⟩
  intro j v
  exact l _ _ (p.future j (Nat.le_of_succ_le v))
    (fun _ hx h => e.apart (Nat.ne_of_gt v) _ hx h)

def next (a : CompactAnalyticParts R W) : e.State (n+1) := (p.advance a).choose

def transition (a : CompactAnalyticParts R W) : p.Link (p.next a) :=
  (p.advance a).choose_spec.some

end State
end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
