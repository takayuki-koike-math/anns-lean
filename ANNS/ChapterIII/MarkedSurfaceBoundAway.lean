module

public import ANNS.ChapterIII.MarkedSurfaceBoundStep

/-! # ANNS III.2.71–72. The stopping bound off a permissible centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal

theorem off_chart (b : Stage π Z) (a : AlongCenter A.ideal Z n) :
    ∃ (S : LocRingSpC) (i : S ⟶ R) (_ : LocallyRingedSpace.IsOpenImmersion i.val)
      (D : Square i (𝟙 S) π), range i.val.base = Zᶜ ∧
      (A.up b a).pull D.lift = A.pull i := by
  let U : Opens R.space := ⟨Zᶜ,(analytic_closed b.over.analytic).isOpen_compl⟩
  let i := inclusion R U
  have hi : range i.val.base = Zᶜ := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  obtain ⟨D⟩ := Separated.avoid_square (b := i) b.over hi.le
  refine ⟨_,i,inferInstance,D,hi,?_⟩
  have e : range D.lift.val.base = π.val.base ⁻¹' Zᶜ := by
    ext y
    rw [mem_preimage,← hi]
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨_,(D.point t).symm⟩,D.above⟩
  rw [along_off b a D.lift e,D.comm,Category.id_comp]

theorem FullBound.away (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (z : FullRegular A n) (v : FullBound A n K k)
    (b : Stage π Z) (a : AlongCenter A.ideal Z n) (he : K ⊆ Zᶜ) :
    FullBound (A.up b a) n (π.val.base ⁻¹' K) k := by
  obtain ⟨S,i,hi,D,e,w⟩ := off_chart b a
  have h := v.pull g hd hn z i
  rw [← w] at h
  have u := FullBound.of_open D.lift h
  have hk : K ⊆ range i.val.base := he.trans e.ge
  have hF := image_fiber D (i.val.base ⁻¹' K)
  rw [image_preimage_eq_of_subset hk] at hF
  rw [← hF]
  exact u

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
