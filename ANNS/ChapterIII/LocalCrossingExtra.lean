module

public import ANNS.ChapterIII.LocalCrossingModels

/-! # ANNS III.2.71–72. Adding an empty component without changing the reduced union -/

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

def extra (D : ι → Set R.space) : Option ι → Set R.space
  | none => ∅
  | some i => D i

theorem extra_boundary (h : Boundary D) : Boundary (extra D) := by
  apply of_axes h.manifold
  intro x
  obtain ⟨u⟩ := h.charts x
  have he (j : Monomial.through (extra D) x) :
      ∃ i : Monomial.through D x, some i.val = j.val := by
    obtain ⟨_|i,hi⟩ := j
    · exact False.elim hi
    exact ⟨⟨i,hi⟩,rfl⟩
  choose t ht using he
  have ht' : Function.Injective t := by
    intro i j e
    exact Subtype.ext ((ht i).symm.trans (by rw [e,ht]))
  let b : Monomial.through (extra D) x ↪ Monomial.through D x := ⟨t,ht'⟩
  refine ⟨_,u.dom,u.map,u.immersion,u.p,u.zero,u.here,b.trans u.slot,?_⟩
  rintro (_|i) z
  · exact ⟨fun e => False.elim e,fun ⟨e,_⟩ => False.elim e⟩
  change u.map.val.base z ∈ D i ↔ _
  rw [u.plane]
  apply exists_congr
  intro hi
  have e : b ⟨some i,hi⟩ = ⟨i,hi⟩ := Subtype.ext (Option.some.inj (ht ⟨some i,hi⟩))
  change z.val _ = 0 ↔ z.val (u.slot (b ⟨some i,hi⟩)) = 0
  rw [e]

def enlarged (A : Finset ι) : Finset (Option ι) := insert none (carried A)

theorem enlarged_size (A : Finset ι) : (enlarged A).card = A.card+1 := by
  rw [enlarged,Finset.card_insert_of_notMem none_carried,carried_size]

theorem extra_union (D : ι → Set R.space) (A : Finset ι) :
    selected (extra D) (enlarged A) = selected D A := by
  ext z
  constructor
  · rintro ⟨_|i,hi,hz⟩
    · exact False.elim hz
    exact ⟨i,some_carried.mp ((Finset.mem_insert.mp hi).resolve_left nofun),hz⟩
  rintro ⟨i,hi,hz⟩
  exact ⟨some i,Finset.mem_insert_of_mem (some_carried.mpr hi),hz⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
