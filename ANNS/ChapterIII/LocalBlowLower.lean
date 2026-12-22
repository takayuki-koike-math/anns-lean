module

public import ANNS.ChapterIII.LocalBlowOff

/-! # ANNS III.2.71–72. Resolution by descending the number of branches outside compact exceptional pieces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1180000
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

/-- This works after *any* preliminary modification over W, provided the
strict transform of the prescribed iterated singular set is blown up. -/
theorem NCOff.drop (a : NCOff R W (n+1)) (p : Over π W)
    (s : Stage ψ (strict π W (iterSing R n))) :
    NCOff N ((ψ ≫ π).val.base ⁻¹' W) n := by
  obtain ⟨T,i,hi,e,b⟩ := p.away
  have l : ∀ x, (i ≫ π).val.base x ∉ W := fun x => e.le ⟨x,rfl⟩
  obtain ⟨g,v⟩ := a.open_part p.target p.targetReduced (i ≫ π) l
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i ψ
  have d := universal_stage D s.over s.smooth (RegularCenter.universal s)
  rw [strict_off (iterSing_analytic p.target n) i l,iterSing_on p.target (i ≫ π) g] at d
  obtain ⟨k,t⟩ := g.drop v (by omega) d
  exact NCOff.of_open s.over.source s.over.sourceReduced D.lift
    (fun _ hx => D.above (e.ge hx)) k t

/-- Resolve an arbitrary number of branches off the exceptional pieces.
At all later stages the support is bounded by the inverse image of Z.
The ambient dimension is allowed to be unbounded. -/
theorem NCOff.resolve (v : NCOff R W n)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (c : W ⊆ Z)
    (a : Split R W) (z : AnalyticSubset R Z) (d : Dense Zᶜ) (l : singular R ⊆ Z) :
    ResolvedIn R Z n := by
  induction n generalizing R with
  | zero => exact a.last h hr w d c (v.zero h hr w)
  | succ n ih =>
    apply a.advance h hr w c z d ((iterSing_sub h n).trans l)
      (iterSing_analytic h n) (v.smooth h hr w)
    intro G N π ψ p s m b
    exact ih (v.drop p s) m.source m.sourceReduced (analytic_preimage w _)
      (preimage_mono c) b (analytic_preimage z _) m.dense (by
        intro x hx
        by_contra e
        exact e (l ((LocalCrossing.singular_off m e).mp hx)))

theorem NCOff.resolve_singular (v : NCOff R W n)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ singular R) (a : Split R W) :
    ResolvedIn R (singular R) n :=
  v.resolve h hr w c a (SingularLocus.analytic h) (dense_outside h hr) Subset.rfl

theorem NCOff.compact_components (v : NCOff R W n)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ singular R) (k : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) :
    ResolvedIn R (singular R) n :=
  v.resolve_singular h hr w c (Split.of_components h w k)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
