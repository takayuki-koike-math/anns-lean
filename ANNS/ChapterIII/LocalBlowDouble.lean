module

public import ANNS.ChapterIII.LocalBlowThree
public import ANNS.ChapterIII.LocalCrossingSingular

/-! # ANNS III.2.71–72. Resolving spaces with at most two normal-crossing branches away from separated compact pieces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1290000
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

/-- Ordinary double crossings at the singular points outside W.
No dimension bound and no numbering of the branches. -/
def DoubleOutside (R : LocRingSpC) (W : Set R.space) : Prop :=
  ∀ x ∈ singular R, x ∉ W → LocalPresentation R x ∧ Depth.count R x ≤ 2

theorem DoubleOutside.open_part (a : DoubleOutside R W)
    (h : IsComplexSpace R) (hr : Reduced R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (v : ∀ x, i.val.base x ∉ W) :
    NC T ∧ Bounded T 2 := by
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

theorem DoubleOutside.single (a : DoubleOutside R W) (h : IsComplexSpace R) (hr : Reduced R) :
    SingleOff R (singular R) W := by
  intro T S i hi v ρ s
  obtain ⟨g,t⟩ := a.open_part h hr i v
  rw [SingularLocus.preimage_open,← Charts.two g (space_out i h)] at s
  obtain ⟨f,b⟩ := g.drop t le_rfl s
  exact Charts.manifold f s.over.source b

theorem DoubleOutside.smooth (a : DoubleOutside R W) (h : IsComplexSpace R)
    (hr : Reduced R) (w : AnalyticSubset R W) :
    SmoothOutside R (singular R) W := by
  let i := inclusion R (outside w)
  obtain ⟨g,t⟩ := a.open_part h hr i (fun x => x.property)
  have r := Charts.smooth g (space_out i h) t le_rfl
  rw [Charts.two g (space_out i h),← SingularLocus.preimage_open i] at r
  intro x hx v
  let y : (R.restrict (outside w)).space := ⟨x,v⟩
  obtain ⟨n,q⟩ := r.2 y hx
  exact ⟨n,(SmoothLocus.open_iff i _).mpr q⟩

theorem DoubleOutside.smoothing (a : DoubleOutside R W) (h : IsComplexSpace R) (hr : Reduced R)
    (w : AnalyticSubset R W) (c : W ⊆ singular R) (b : Split R W) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f :=
  SingleOff.smoothing (a.single h hr) h hr w c b (a.smooth h hr w)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
