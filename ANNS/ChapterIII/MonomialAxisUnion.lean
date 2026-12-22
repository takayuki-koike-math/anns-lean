module

public import ANNS.ChapterIII.MonomialAxisCenter
public import ANNS.ChapterIII.DimensionOfUnion

/-! # ANNS III.2.71–72. Finite unions of labelled components as hypersurfaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches
variable {A B : Set R.space}

theorem pure_union (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hb : AnalyticSubset R B)
    (h₁ : PureCodim R A n) (h₂ : PureCodim R B n) : PureCodim R (A ∪ B) n := by
  intro p hp
  by_cases hpa : p ∈ A
  · by_cases hpb : p ∈ B
    · unfold Codimension.atPoint Codimension.inside
      rw [Dimension.union h]
      rcases le_total (Dimension.ofGerm R p (setGerm R p A))
          (Dimension.ofGerm R p (setGerm R p B)) with he|he
      · rw [max_eq_right he]; exact h₂ p hpb
      rw [max_eq_left he]; exact h₁ p hpa
    have e : setGerm R p (A ∪ B) = setGerm R p A := by
      rw [setGerm_eq]
      filter_upwards [(analytic_closed hb).isOpen_compl.mem_nhds hpb] with q hq
      exact or_iff_left hq
    unfold Codimension.atPoint Codimension.inside
    rw [e]; exact h₁ p hpa
  have e : setGerm R p (A ∪ B) = setGerm R p B := by
    rw [setGerm_eq]
    filter_upwards [(analytic_closed ha).isOpen_compl.mem_nhds hpa] with q hq
    exact or_iff_right hq
  unfold Codimension.atPoint Codimension.inside
  rw [e]; exact h₂ p (hp.resolve_left hpa)

def selected (D : ι → Set R.space) (C : Finset ι) : Set R.space :=
  {p | ∃ i ∈ C, p ∈ D i}

theorem select_insert (D : ι → Set R.space) (C : Finset ι) (i : ι) :
    selected D (insert i C) = D i ∪ selected D C := by
  ext p
  simp [selected,or_and_right,exists_or]

theorem Boundary.hypersurface (b : Boundary D) (C : Finset ι) :
    Hypersurface R (selected D C) := by
  induction C using Finset.induction_on with
  | empty =>
    have he : selected D ∅ = ∅ := by ext; simp [selected]
    rw [he]
    exact ⟨b.manifold,finite_analytic b.space finite_empty,fun _ hp => hp.elim⟩
  | @insert i C _ ih =>
    rw [select_insert]
    exact ⟨b.manifold,analytic_union (b.analytic i) ih.2.1,
      pure_union b.space (b.analytic i) ih.2.1 (b.one i).2 ih.2.2⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
