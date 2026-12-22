module

public import ANNS.ChapterIII.MonomialPanelBoundary

/-! # ANNS III.2.71–72. Strict transforms of every finite subfamily and separation of the center labels -/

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

theorem Boundary.relabel (h : Boundary D) (s : σ ↪ ι) : Boundary (D ∘ s) := by
  refine ⟨h.manifold,fun i => h.analytic (s i),fun z => ?_⟩
  obtain ⟨u⟩ := h.charts z
  let r : through (D ∘ s) z ↪ through D z :=
    ⟨fun i => ⟨s i.val,i.property⟩,fun _ _ he =>
      Subtype.ext (s.injective (congrArg (fun l : through D z => l.val) he))⟩
  exact ⟨u.dim,u.dom,u.map,u.immersion,u.p,u.zero,u.here,r.trans u.slot,
    fun i q => u.plane (s i) q⟩

def oldFamily (π : T ⟶ R) (D : ι → Set R.space) (C : Finset ι) : ι → Set T.space :=
  fun i => strict π (stratum D C) (D i)

theorem Boundary.strict [Finite ι] (h : Boundary D) (hc : C.Nonempty)
    (d : Stage π (stratum D C)) : Boundary (oldFamily π D C) :=
  (h.up hc d).relabel ⟨some,fun _ _ he => Option.some.inj he⟩

theorem strict_selected (π : T ⟶ R) (D : ι → Set R.space) (C B : Finset ι) :
    strict π (stratum D C) (selected D B) = selected (oldFamily π D C) B := by
  induction B using Finset.induction_on with
  | empty =>
    have he : selected D ∅ = ∅ := by ext; simp [selected]
    have he' : selected (oldFamily π D C) ∅ = ∅ := by ext; simp [selected]
    simp [he,he',strict]
  | @insert i B _ ih =>
    rw [select_insert,select_insert,← ih,strict,union_sdiff_distrib,preimage_union,closure_union]
    rfl

theorem Boundary.disjoint (h : Boundary D) (hc : C.Nonempty)
    (d : Stage π (stratum D C)) : stratum (oldFamily π D C) C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨i,hi,he⟩ := h.missing hc (universal d) z
  exact he (hz i hi)

theorem Boundary.strict_simple [Finite ι] (h : Boundary D) (hc : C.Nonempty)
    (d : Stage π (stratum D C)) (B : Finset ι) :
    Simple T (Modification.strict π (stratum D C) (selected D B)) := by
  rw [strict_selected]
  exact (h.strict hc d).simple B

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
