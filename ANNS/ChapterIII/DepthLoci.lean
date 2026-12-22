module

public import ANNS.ChapterIII.DepthFormula

/-! # ANNS III.2.71–72. The singular locus and the smooth deepest center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth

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

theorem two_iff : 2 ≤ (here D A x).card ↔ x ∈ seam D A := by
  constructor
  · intro he
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp he
    exact ⟨i,(mem_here.mp hi).1,j,(mem_here.mp hj).1,hij,(mem_here.mp hi).2,(mem_here.mp hj).2⟩
  rintro ⟨i,hi,j,hj,hij,h₁,h₂⟩
  exact Finset.one_lt_card.mpr ⟨i,mem_here.mpr ⟨hi,h₁⟩,j,mem_here.mpr ⟨hj,h₂⟩,hij⟩

theorem two_eq (h : Boundary D) (A : Finset ι) :
    atLeast (unionSpace D A) 2 = singular (unionSpace D A) := by
  rw [Separation.singular_eq h]
  ext p
  change 2 ≤ count (unionSpace D A) p ↔ _
  rw [formula h]
  exact two_iff

theorem anti (R : LocRingSpC) (h : n ≤ m) : atLeast R m ⊆ atLeast R n :=
  fun _ he => h.trans he

theorem below (h : Boundary D) (ha : A.card < n) :
    atLeast (unionSpace D A) n = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun p hp => ha.not_ge (le_trans hp (count_le h p))

theorem top_smooth (h : Boundary D) (hn : 2 ≤ n) (ha : A.card ≤ n) :
    Smooth (unionSpace D A) (atLeast (unionSpace D A) n) := by
  rcases ha.eq_or_lt with e|l
  · subst n
    rw [deepest h]
    exact center_smooth h (Finset.Subset.refl _) hn
  rw [below h l]
  exact ⟨empty_analytic _,fun _ he => False.elim he⟩

theorem carried_size (A : Finset ι) : (carried A).card = A.card :=
  Finset.card_map (oldIndex ι)

theorem after (h : Boundary D) (hc : A.Nonempty)
    (d : BlowsUp (vanishing R (stratum D A)) π) (y : T.space) :
    (here (upstairs π D A) (carried A) y).card < A.card := by
  obtain ⟨i,hi,he⟩ := h.missing hc d y
  have hs : here (upstairs π D A) (carried A) y ⊂ carried A :=
    ⟨here_subset _ _ _,fun e => he (mem_here.mp (e (some_carried.mpr hi))).2⟩
  exact (Finset.card_lt_card hs).trans_eq (carried_size _)

theorem drops [Finite ι] (h : Boundary D) (hc : A.Nonempty)
    (d : Stage π (stratum D A)) (p : (unionSpace (upstairs π D A) (carried A)).space) :
    count (unionSpace (upstairs π D A) (carried A)) p < A.card := by
  rw [formula (h.up hc d)]
  exact after h hc (universal d) _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
