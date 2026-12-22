module

public import ANNS.ChapterIII.LocalCrossingCompact

/-! # ANNS III.2.71–72. All branch-count strata are analytic in the normal-crossing charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

def locus (D : ι → Set R.space) (A : Finset ι) (k : ℕ) : Set R.space :=
  selected (stratum D) (A.powersetCard k)

theorem mem_locus : x ∈ locus D A k ↔ k ≤ (here D A x).card := by
  constructor
  · rintro ⟨C,hc,he⟩
    obtain ⟨ha,hk⟩ := Finset.mem_powersetCard.mp hc
    exact hk.ge.trans (Finset.card_le_card (show C ⊆ here D A x from
      fun i hi => mem_here.mpr ⟨ha hi,he i hi⟩))
  intro hl
  have hp : 0 < ((here D A x).powersetCard k).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hl
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hp
  obtain ⟨hc,hk⟩ := Finset.mem_powersetCard.mp hC
  exact ⟨C,Finset.mem_powersetCard.mpr ⟨hc.trans (here_subset _ _ _),hk⟩,
    fun _ hi => (mem_here.mp (hc hi)).2⟩

theorem union_strata (h : Boundary D) (F : Finset (Finset ι)) :
    AnalyticSubset R (selected (stratum D) F) := by
  induction F using Finset.induction_on with
  | empty =>
    have e : selected (stratum D) ∅ = ∅ := by ext; simp [selected]
    rw [e]
    exact empty_analytic _
  | @insert i F _ ih =>
    have e : selected (stratum D) (insert i F) =
        stratum D i ∪ selected (stratum D) F := by
      ext p
      simp [selected,or_and_right,exists_or]
    rw [e]
    exact analytic_union (h.intersection i) ih

theorem locus_eq (h : Boundary D) (A : Finset ι) (k : ℕ) :
    atLeast (unionSpace D A) k = (embed D A).val.base ⁻¹' locus D A k := by
  ext p
  change k ≤ Depth.count (unionSpace D A) p ↔ (embed D A).val.base p ∈ locus D A k
  rw [formula h,mem_locus]

theorem Charts.analytic (g : Charts E) (h : IsComplexSpace R) (k : ℕ) :
    AnalyticSubset R (atLeast R k) := by
  apply analytic_all.mpr
  intro x
  obtain ⟨a,p,rfl⟩ := g x
  apply ANNS.ChapterIII.GradientGraph.analytic_of_open h a.space a.enter
  apply analytic_germ
  rw [a.locus h,Piece.obj,locus_eq a.good]
  exact analytic_preimage (union_strata a.good _) _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
