module

public import ANNS.ChapterIII.LocalBlowIterate
public import ANNS.ChapterIII.LocalBlowAdvance

/-! # ANNS III.2.71–72. A canonical deepest center on the normal crossing part -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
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

/-- No branch labelling is required. The index n allows n+1 branches
at each singular point outside W. -/
def NCOff (R : LocRingSpC) (W : Set R.space) (n : ℕ) : Prop :=
  ∀ x ∈ singular R, x ∉ W → LocalPresentation R x ∧ Depth.count R x ≤ n+1

theorem NCOff.open_part (a : NCOff R W n)
    (h : IsComplexSpace R) (hr : Reduced R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (v : ∀ x, i.val.base x ∉ W) :
    NC T ∧ Bounded T (n+1) := by
  have g := space_out i h
  have k : NC T := by
    apply (LocalCrossing.open_iff h hr i).mpr
    apply in_good
    rintro _ ⟨⟨p,rfl⟩,b⟩
    exact (a _ b (v p)).1
  refine ⟨k,?_⟩
  intro p
  by_cases e : p ∈ singular T
  · rw [← count_open i h g]
    exact (a _ ((SingularLocus.preimage_open i).ge e) (v p)).2
  rw [← Charts.two k g] at e
  change ¬ 2 ≤ Depth.count T p at e
  omega

theorem NCOff.of_open (h : IsComplexSpace R) (hr : Reduced R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (c : Wᶜ ⊆ range i.val.base) (g : NC T) (v : Bounded T (n+1)) :
    NCOff R W n := by
  intro x _ e
  obtain ⟨y,rfl⟩ := c e
  exact ⟨(LocalCrossing.open_iff h hr i).mp g (mem_range_self y),
    (count_open i h (space_out i h) y).trans_le (v y)⟩

theorem NCOff.zero (a : NCOff R W 0) (h : IsComplexSpace R) (hr : Reduced R)
    (w : AnalyticSubset R W) : singular R ⊆ W := by
  let i := inclusion R (outside w)
  obtain ⟨g,b⟩ := a.open_part h hr i (fun x => x.property)
  have t := Charts.manifold g (space_out i h) b
  intro x hx
  by_contra e
  let y : (R.restrict (outside w)).space := ⟨x,e⟩
  exact ((SingularLocus.preimage_open i).le (show y ∈ i.val.base ⁻¹' singular R from hx))
    (t.chart y)

theorem NCOff.smooth (a : NCOff R W (n+1)) (h : IsComplexSpace R)
    (hr : Reduced R) (w : AnalyticSubset R W) :
    SmoothOutside R (iterSing R n) W := by
  let i := inclusion R (outside w)
  obtain ⟨g,b⟩ := a.open_part h hr i (fun x => x.property)
  have t := Charts.smooth g (space_out i h) b (by omega)
  rw [← iterSing_on h i g n] at t
  intro x hx v
  let y : (R.restrict (outside w)).space := ⟨x,v⟩
  obtain ⟨k,r⟩ := t.2 y hx
  exact ⟨k,(SmoothLocus.open_iff i _).mpr r⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
