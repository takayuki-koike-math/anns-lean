module

public import ANNS.ChapterIII.MarkedTailClean

/-! # ANNS III.2.71–72. The first mark gives logarithmic resolution with local hypotheses -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

theorem Route.onto (p : r.Unrestricted) : Function.Surjective π.val.base := by
  induction r with
  | chart i => exact (show Over i ∅ from p).onto
  | blow b => exact b.over.onto
  | comp _ _ ih il => exact (ih p.1).comp (il p.2)

theorem Route.Ends.dense_of_one (f : r.Ends A 1 ∅)
    (g : IsComplexManifold R) (p : r.Unrestricted) : Dense A.ideal.supportᶜ := by
  have t : Modules.Invertible (A.pull π).ideal.asModule := by
    rw [f.total_one g]
    exact r.exceptional_line g
  have h := (nonzero_of_invertible t).dense (r.manifold g) (A.pull π).finite
  rw [FiniteIdeal.support_pull,← preimage_compl] at h
  apply dense_iff_inter_open.mpr
  intro V hv e
  obtain ⟨z,hz,ha⟩ := h.inter_open_nonempty _ (hv.preimage π.val.base.hom.continuous)
    (e.preimage (Route.onto p))
  exact ⟨π.val.base z,hz,ha⟩

theorem Clean.log (u : Clean g ∅ A 1 univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution A.ideal π := by
  obtain ⟨T,π,r,D,p,f,w,z⟩ := u
  have v : r.Ends A 1 ∅ := ⟨D,f,by
    simpa only [compl_univ,subset_empty_iff,image_eq_empty] using z⟩
  rw [Route.boundary,preimage_empty,empty_union] at w
  exact ⟨T,π,v.log g p (v.dense_of_one g p) w⟩

theorem CleanNear.log (u : CleanNear g ∅ A 1 K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict A.ideal U) π := by
  obtain ⟨U,k,hU,a⟩ := u
  rw [preimage_empty] at a
  exact ⟨U,hU,a.log⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
