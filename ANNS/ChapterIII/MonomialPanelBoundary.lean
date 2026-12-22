module

public import ANNS.ChapterIII.MonomialPanelRelabel

/-! # ANNS III.2.71–72. Stability of the labelled boundary under every coordinate blow-up -/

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

variable [Finite ι]

include c in
theorem Panel.axes (h : Boundary D) (hy : π.val.base y = x) :
    Nonempty (Axes (upstairs π D C) y) := by
  apply axes_updated b.slot (some c.key) (h.up_closed π C) c.map c.p c.here
  · exact fun _ => ⟨c.key,rfl,c.exceptional⟩
  intro i hi
  have hh : x ∈ D i := hy ▸ h.old hi
  have ht : c.map.val.base c.p ∈ upstairs π D C (some i) := by rwa [c.here]
  have hn := ((c.old_iff hh c.p).mp ht).1
  exact ⟨hh,fun e => hn (Option.some.inj e.symm),
    fun q => (c.old_iff hh q).trans (and_iff_right hn)⟩

theorem Boundary.away_axes (h : Boundary D) (ha : Away π (stratum D C))
    (hy : π.val.base y ∉ stratum D C) : Nonempty (Axes (upstairs π D C) y) := by
  obtain ⟨S,i,hi,he,ho⟩ := ha
  obtain ⟨z,hz⟩ := he.ge (show y ∈ π.val.base ⁻¹' (stratum D C)ᶜ from hy)
  obtain ⟨a⟩ := h.charts (π.val.base y)
  have ht : a.map.val.base a.p = (i ≫ π).val.base z :=
    a.here.trans (congrArg π.val.base hz.symm)
  obtain ⟨B,g,k,q,hg,hq,hc,_,hu⟩ :=
    overlap_chart a.map (i ≫ π) (p := a.p) (y := z) ht (Equiv.refl _)
  let _ := comp_open g i
  apply axes_updated a.slot none (h.up_closed π C) (g ≫ i) q ((congrArg i.val.base hq).trans hz)
  · exact fun h' => (hy h').elim
  intro l hl
  have hl' := h.old hl
  refine ⟨hl',nofun,fun v => ?_⟩
  have hv : π.val.base ((g ≫ i).val.base v) ∉ stratum D C := he.le ⟨g.val.base v,rfl⟩
  have h₁ : π.val.base ((g ≫ i).val.base v) = a.map.val.base (k.val.base v) :=
    map_comp _ _ hc v
  change (g ≫ i).val.base v ∈ strict π (stratum D C) (D l) ↔ _
  rw [strict_off π (h.closed l) hv,h₁,a.on hl',hu]
  rfl

theorem Boundary.up (h : Boundary D) (hc : C.Nonempty) (d : Stage π (stratum D C)) :
    Boundary (upstairs π D C) := by
  refine of_axes (RegularCenter.manifold h.manifold d) (fun y => ?_)
  by_cases hy : π.val.base y ∈ stratum D C
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hc))
    obtain ⟨m,⟨a⟩⟩ := h.align hy hn
    obtain ⟨c⟩ := panel_at a.chart (universal d) (y := y) rfl
    exact c.axes h rfl
  exact h.away_axes d.over.away hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
