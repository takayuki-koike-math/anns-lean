module

public import ANNS.ChapterIII.LocalCrossingRegular

/-! # ANNS III.2.71–72. The largest open normal-crossing part and its subdomains -/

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

open Dimension
open scoped ENat

theorem LocalPresentation.preimage (hy : LocalPresentation R (c.val.base y))
    (h : IsComplexSpace R) (hr : Reduced R)
    [hc : LocallyRingedSpace.IsOpenImmersion c.val] : LocalPresentation T y := by
  obtain ⟨a,ha⟩ := piece_of_presentation h hr hy
  obtain ⟨b,hb⟩ := a.intersect (OpenLift.image c)
  obtain ⟨u,hu,eq⟩ := sub_open b.enter c (hb.le.trans inter_subset_right)
  obtain ⟨p,hp⟩ := hb.ge (show c.val.base y ∈ a.region ∩ (OpenLift.image c : Set R.space)
    from ⟨ha,mem_range_self _⟩)
  have e : u.val.base p = y := hc.base_open.injective
    ((congrArg (fun f : b.obj ⟶ R => f.val.base p) eq).trans hp)
  have hp' := (nc_iff b.space b.reduced).mp (nc_union b.good b.parts) p
  rw [← e]
  exact hp'.image u

theorem open_iff (h : IsComplexSpace R) (hr : Reduced R)
    (c : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion c.val] :
    NC T ↔ range c.val.base ⊆ (goodPart R : Set R.space) := by
  rw [nc_iff (space_out c h) (ReducedFunctions.reduced_open c hr)]
  constructor
  · rintro g _ ⟨y,rfl⟩
    exact (g y).image c
  intro g y
  exact LocalPresentation.preimage (c := c) (g (mem_range_self y)) h hr

theorem on_open (h : IsComplexSpace R) (hr : Reduced R) (V : Opens R.space) :
    NC (R.restrict V) ↔ V ≤ goodPart R := by
  rw [open_iff h hr (inclusion R V),OpenLift.incl_range]
  rfl

theorem on_good (h : IsComplexSpace R) (hr : Reduced R) : NC (R.restrict (goodPart R)) :=
  (on_open h hr _).mpr le_rfl

theorem LocalPresentation.upper (e : LocalPresentation R x) (h : IsComplexSpace R)
    (hr : Reduced R) : ∀ᶠ y in 𝓝 x, Depth.count R y ≤ Depth.count R x := by
  obtain ⟨a,ha⟩ := piece_of_presentation h hr e
  obtain ⟨b,hb,he,_⟩ := a.trim h ha
  filter_upwards [b.open_region.mem_nhds hb] with y hy
  exact (b.bound h hy).trans_eq he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
