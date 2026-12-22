module

public import ANNS.ChapterIII.MonomialPanelOld

/-! # ANNS III.2.71–72. Total inverse images of selected and unselected labels -/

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

theorem Boundary.unchanged (h : Boundary D) (hc : C.Nonempty)
    (d : BlowsUp (vanishing R (stratum D C)) π) {i : ι} (hi : i ∉ C) :
    π.val.base ⁻¹' D i = oldFamily π D C i := by
  refine Set.Subset.antisymm ?_ (strict_subset π _ (h.closed i))
  intro z hz
  by_cases hy : π.val.base z ∈ stratum D C
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hc))
    obtain ⟨m,⟨a⟩⟩ := h.align hy hn
    obtain ⟨t⟩ := panel_at a.chart d (y := z) rfl
    have hh : π.val.base z ∈ D i := hz
    obtain ⟨j,hj⟩ := a.free ⟨i,hh⟩ hi
    have he : π.val.base (t.map.val.base t.p) ∈ D i := by rwa [t.here]
    rw [t.point,a.on hh,hj,t.fixed] at he
    have hu : t.map.val.base t.p ∈ upstairs π D C (some i) := by
      rw [t.old_iff hh,hj]
      exact ⟨separate j t.pivot,he⟩
    rw [t.here] at hu
    exact hu
  exact (strict_off π (h.closed i) hy).mpr hz

theorem Boundary.chosen (h : Boundary D) (π : T ⟶ R) {i : ι} (hi : i ∈ C) :
    π.val.base ⁻¹' D i = oldFamily π D C i ∪ upstairs π D C none :=
  total_set π (h.closed i) (fun _ hz => hz i hi)

theorem Boundary.next [Finite ι] (h : Boundary D) (hc : C.Nonempty) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π (stratum D C) ∧
      Boundary (upstairs π D C) ∧ Refines (faces D) C (faces (upstairs π D C)) := by
  obtain ⟨T,π,t,d,_⟩ := h.blow hc
  exact ⟨T,π,t,h.up hc t,h.refines hc d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
