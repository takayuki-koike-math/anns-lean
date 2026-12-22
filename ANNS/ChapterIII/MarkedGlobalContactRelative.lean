module

public import ANNS.ChapterIII.MarkedGlobalContactSubdivisor

/-! # ANNS III.2.71–72. Relative logarithmic resolution and simple normal crossings for the combined total image. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

theorem Clean.relative_log (u : Clean g Z A 1 univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution A.ideal π ∧
      Simple T (π.val.base ⁻¹' (Z ∪ A.ideal.support)) := by
  obtain ⟨T,π,r,D,p,f,w,z⟩ := u
  have v : r.Ends A 1 ∅ := ⟨D,f,by
    simpa only [compl_univ,subset_empty_iff,image_eq_empty] using z⟩
  have a := simple_part (A := r.exceptionalProduct g) w (r.exceptional_line g)
    (show (r.exceptionalProduct g).ideal.support ⊆ r.boundary g Z from subset_union_right)
  refine ⟨T,π,v.log g p (v.dense_of_one g p) a,?_⟩
  rw [preimage_union,← FiniteIdeal.support_pull,v.total_one g]
  exact w

theorem CleanNear.relative_log (u : CleanNear g Z A 1 K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
        LogResolution (Resolution.restrict A.ideal U) π ∧
        Simple T ((π ≫ inclusion R U).val.base ⁻¹' (Z ∪ A.ideal.support)) := by
  obtain ⟨U,k,hU,a⟩ := u
  obtain ⟨T,π,b,w⟩ := a.relative_log
  rw [A.support_pull,← preimage_union] at w
  exact ⟨U,hU,T,π,b,w⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
