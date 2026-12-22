module

public import ANNS.ChapterIII.MonomialPanelStrict

/-! # ANNS III.2.71–72. Exceptional label and strict transforms, with the missing pivot -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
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

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {b : Aligned D C x m (n+1)} (c : Panel π y b.chart)

def upstairs (π : T ⟶ R) (D : ι → Set R.space) (C : Finset ι) : Option ι → Set T.space
  | none => π.val.base ⁻¹' stratum D C
  | some i => strict π (stratum D C) (D i)

theorem Boundary.up_closed (h : Boundary D) (π : T ⟶ R) (C : Finset ι) :
    ∀ j, IsClosed (upstairs π D C j)
  | none => (analytic_closed (h.intersection C)).preimage π.val.base.hom.continuous
  | some _ => isClosed_closure

theorem Boundary.old (h : Boundary D) {i : ι} (hi : y ∈ upstairs π D C (some i)) :
    π.val.base y ∈ D i := strict_subset π _ (h.closed i) hi

theorem Panel.old_iff {i : ι} (hi : x ∈ D i) (q : c.dom) :
    c.map.val.base q ∈ upstairs π D C (some i) ↔
      b.slot ⟨i,hi⟩ ≠ c.key ∧ q.val (b.slot ⟨i,hi⟩) = 0 :=
  c.strict_iff (b.on hi) q

abbrev Panel.index : C := b.index.symm c.pivot

theorem Panel.pivot_slot :
    b.slot ⟨c.index.val,b.center _ c.index.property⟩ = c.key := by
  rw [b.last,Panel.index,b.index.apply_symm_apply]

theorem Panel.missing (q : c.dom) :
    c.map.val.base q ∉ upstairs π D C (some c.index.val) :=
  fun h => ((c.old_iff (b.center _ c.index.property) q).mp h).1 c.pivot_slot

include c in
theorem Panel.missing_at : ∃ i ∈ C, y ∉ upstairs π D C (some i) := by
  refine ⟨c.index.val,c.index.property,?_⟩
  exact Eq.mp (congrArg (fun z => z ∉ upstairs π D C (some c.index.val)) c.here) (c.missing c.p)

theorem Boundary.missing (h : Boundary D) (hc : C.Nonempty)
    (d : BlowsUp (vanishing R (stratum D C)) π) (y : T.space) :
    ∃ i ∈ C, y ∉ upstairs π D C (some i) := by
  by_cases hy : π.val.base y ∈ stratum D C
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hc))
    obtain ⟨m,⟨a⟩⟩ := h.align hy hn
    obtain ⟨c⟩ := panel_at a.chart d (y := y) rfl
    exact c.missing_at
  by_contra! hs
  exact hy (fun i hi => h.old (hs i hi))

theorem Boundary.refines (h : Boundary D) (hc : C.Nonempty)
    (d : BlowsUp (vanishing R (stratum D C)) π) :
    Refines (faces D) C (faces (upstairs π D C)) := by
  rintro _ ⟨y,rfl⟩
  exact ⟨_,⟨π.val.base y,rfl⟩,fun _ hi => h.old hi,fun he => mem_stratum.mp he,
    h.missing hc d y⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
