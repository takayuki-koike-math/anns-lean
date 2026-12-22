module

public import ANNS.ChapterIII.MarkedCleanOpen

/-! # ANNS III.2.71–72. Composing geometric resolutions on a common neighbourhood of the original set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

namespace CleanNear

theorem from_range (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (e : K ⊆ range j.val.base)
    (w : Clean (OpenRestriction.manifold j h) (j.val.base ⁻¹' Z) (A.pull j) n univ k) :
    CleanNear h Z A n K :=
  ⟨OpenLift.image j,k,e,w.smaller (h := h) j (inclusion R (OpenLift.image j))
    (by rw [OpenLift.incl_range]; exact subset_rfl)⟩

theorem descend (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (e : K ⊆ range j.val.base)
    (a : CleanNear (OpenRestriction.manifold j h) (j.val.base ⁻¹' Z) (A.pull j) n
      (j.val.base ⁻¹' K)) : CleanNear h Z A n K := by
  obtain ⟨U,k,w,t⟩ := a
  let i := inclusion S U
  let _ := comp_open i j
  apply from_range (k := k) (i ≫ j)
  · intro x hx
    obtain ⟨y,rfl⟩ := e hx
    exact ⟨⟨y,w hx⟩,rfl⟩
  rw [FiniteIdeal.pull_comp]
  exact t

theorem mono (v : CleanNear h Z A n K) (e : W₀ ⊆ K) : CleanNear h Z A n W₀ := by
  obtain ⟨U,k,w,t⟩ := v
  exact ⟨U,k,e.trans w,t⟩

theorem prepend (p : r.Unrestricted) (t : r.Follow A n D)
    (a : CleanNear (r.manifold h) (r.boundary h Z) D n (π.val.base ⁻¹' K)) :
    CleanNear h Z A n K := by
  obtain ⟨V,d,hV,v⟩ := a
  let U : Opens R.space := ⟨_,((Route.proper p).isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hU : K ⊆ U := by
    rintro _ hx ⟨y,hy,rfl⟩
    exact hy (hV hx)
  obtain ⟨L,q,Y,s,l,e,z⟩ := Route.restrict_product h p (inclusion R U)
  have hw : range Y.lift.val.base ⊆ range (inclusion T V).val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨y,rfl⟩
    by_contra hh
    exact (q.val.base y).property ⟨_,hh,Y.point y⟩
  have b := v.smaller (h := r.manifold h) _ _ hw
  refine ⟨U,k+d,hU,Clean.prepend l (z t) ?_⟩
  rw [preimage_univ,Route.boundary_square Y e]
  exact b

end CleanNear

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
