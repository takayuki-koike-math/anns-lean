module

public import ANNS.ChapterIII.MonomialAdaptedCenter

/-! # ANNS III.2.71–72. The strict transforms and the exceptional divisor in simultaneous blowup coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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
variable {W : Set R.space} {i : ι} {k : ℕ}

variable [Finite ι]

theorem CenterAxes.after_axes (b : CenterAxes D Z x m (n+1)) (c : Panel π y b.chart)
    (h : Boundary D) (hz : IsClosed Z) (hy : π.val.base y = x) :
    Nonempty (Axes (after π D Z) y) := by
  apply axes_updated b.slot (some c.key) (h.after_closed π hz) c.map c.p c.here
  · exact fun _ => ⟨c.key,rfl,c.exceptional⟩
  intro i hi
  have hh : x ∈ D i := hy ▸ h.after_old hi
  have ht : c.map.val.base c.p ∈ strict π Z (D i) := by
    rw [c.here]
    exact hi
  have he := c.strict_iff (b.plane ⟨i,hh⟩)
  have hn := ((he c.p).mp ht).1
  exact ⟨hh,fun e => hn (Option.some.inj e.symm),fun q => (he q).trans (and_iff_right hn)⟩

theorem Boundary.after_away (hZ : IsClosed Z) (h : Boundary D) (ha : Away π Z)
    (hy : π.val.base y ∉ Z) : Nonempty (Axes (after π D Z) y) := by
  obtain ⟨S,i,hi,he,ho⟩ := ha
  obtain ⟨z,hz⟩ := he.ge (show y ∈ π.val.base ⁻¹' Zᶜ from hy)
  obtain ⟨a⟩ := h.charts (π.val.base y)
  have ht : a.map.val.base a.p = (i ≫ π).val.base z :=
    a.here.trans (congrArg π.val.base hz.symm)
  obtain ⟨B,g,k,q,hg,hq,hc,_,hu⟩ :=
    overlap_chart a.map (i ≫ π) (p := a.p) (y := z) ht (Equiv.refl _)
  let _ := comp_open g i
  apply axes_updated a.slot none (h.after_closed π hZ) (g ≫ i) q ((congrArg i.val.base hq).trans hz)
  · exact fun h' => (hy h').elim
  intro l hl
  have hl' := h.after_old hl
  refine ⟨hl',nofun,fun v => ?_⟩
  have hv : π.val.base ((g ≫ i).val.base v) ∉ Z := he.le ⟨g.val.base v,rfl⟩
  have h₁ : π.val.base ((g ≫ i).val.base v) = a.map.val.base (k.val.base v) :=
    map_comp _ _ hc v
  change (g ≫ i).val.base v ∈ strict π Z (D l) ↔ _
  rw [strict_off π (h.closed l) hv,h₁,a.on hl',hu]
  rfl


theorem Boundary.adapted (h : Boundary D) (w : CompatibleCenter D Z)
    (d : Stage π Z) : Boundary (after π D Z) := by
  have hz := analytic_closed d.smooth.1
  refine of_axes (RegularCenter.manifold h.manifold d) (fun y => ?_)
  by_cases hy : π.val.base y ∈ Z
  · obtain ⟨m,n,⟨a⟩⟩ := w _ hy
    obtain ⟨c⟩ := panel_at a.chart (universal d) (y := y) rfl
    exact a.after_axes c h hz rfl
  exact h.after_away hz d.over.away hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
