module

public import ANNS.ChapterIII.LocalCrossingCylinder

/-! # ANNS III.2.71–72. It suffices to ask for crossing charts at singular points -/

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

theorem LocalPresentation.image (hy : LocalPresentation T y) (c : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion c.val] : LocalPresentation R (c.val.base y) := by
  obtain ⟨L,i,hi,⟨p,rfl⟩,g⟩ := hy
  exact ⟨L,i ≫ c,comp_open _ _,⟨p,rfl⟩,g⟩

theorem presentation_regular (hx : x ∈ regular R) : LocalPresentation R x := by
  obtain ⟨n,f⟩ := hx
  obtain ⟨a,_⟩ := f.patch
  have h := example_2_3_domain a.V
  have u := (nc_iff (example_2_31_i h) (Components.manifold_reduced h)).mp
    (nc_domain a.V) a.center
  rw [← a.atCenter]
  exact u.image a.i

theorem nc_manifold (k : IsComplexManifold R) : NC R :=
  (nc_iff (example_2_31_i k) (Components.manifold_reduced k)).mpr
    (fun x => presentation_regular (k.chart x))

theorem singular_iff (h : IsComplexSpace R) (hr : Reduced R) :
    NC R ↔ ∀ x ∈ singular R, LocalPresentation R x := by
  refine ⟨fun g x _ => (nc_iff h hr).mp g x,(nc_iff h hr).mpr ∘ ?_⟩
  intro f x
  by_cases hx : x ∈ regular R
  · exact presentation_regular hx
  exact f x hx

def goodPart (R : LocRingSpC) : Opens R.space where
  carrier := {x | LocalPresentation R x}
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨T,i,hi,hx,g⟩
    filter_upwards [hi.base_open.isOpen_range.mem_nhds hx] with y hy
    exact ⟨T,i,hi,hy,g⟩

theorem bad_singular (R : LocRingSpC) :
    (goodPart R : Set R.space)ᶜ ⊆ singular R :=
  fun _ hx he => hx (presentation_regular he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
