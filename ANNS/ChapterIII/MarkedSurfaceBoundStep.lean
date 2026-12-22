module

public import ANNS.ChapterIII.MarkedSurfaceBoundPull

/-! # ANNS III.2.71–72. The full bound drops above a locally full centre -/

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

namespace FullBound

theorem step_open (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (z : FullRegular A n) (v : FullBound A n K (k+1))
    (b : Stage π Z) (a : AlongCenter A.ideal Z n)
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hk : K ⊆ range i.val.base)
    (e : i.val.base ⁻¹' locus A.ideal n = i.val.base ⁻¹' Z) :
    FullBound (A.up b a) n (π.val.base ⁻¹' K) k := by
  obtain ⟨L,q,⟨D⟩⟩ := inverse_image i π
  have f := (A.locus_pull i n).trans e
  have t : Stage q (locus (A.pull i).ideal n) := f.symm ▸ stage_pull D b
  have u : AlongCenter (A.pull i).ideal (locus (A.pull i).ideal n) n := by
    rw [f]
    exact a.restrict i
  have h := FullBound.next (v.pull g hd hn z i) t u
  rw [FiniteIdeal.up_square D b t rfl f a u] at h
  have w := FullBound.of_open D.lift h
  rw [image_fiber D,image_preimage_eq_of_subset hk] at w
  exact w

theorem step_at (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (z : FullRegular A n) (v : FullBound A n {x} (k+1))
    (b : Stage π Z) (a : AlongCenter A.ideal Z n)
    (e : locus A.ideal n =ᶠ[𝓝 x] Z) :
    FullBound (A.up b a) n (π.val.base ⁻¹' {x}) k := by
  obtain ⟨U,hu,t,hx⟩ := mem_nhds_iff.mp e
  refine v.step_open g hd hn z b a (inclusion R ⟨U,t⟩)
    (singleton_subset_iff.mpr ⟨⟨x,hx⟩,rfl⟩) ?_
  ext y
  exact hu y.property

end FullBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
