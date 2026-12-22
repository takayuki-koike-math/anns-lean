module

public import ANNS.ChapterIII.MonomialInteriorDivisor

/-! # ANNS III.2.71–72. Marked resolution by centers compatible with the boundary at every step. -/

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

/-- A finite sequence with the stated controls at each center. Open restrictions
have to contain the entire compact target at the current stage. -/
inductive AdaptedResolution : {R : LocRingSpC} → Set R.space → FiniteIdeal R →
    ℕ → Set R.space → Prop
  | finish {R : LocRingSpC} {Z K : Set R.space} {A : FiniteIdeal R} {n : ℕ}
      (e : locus A.ideal n ⊆ Kᶜ) : AdaptedResolution Z A n K
  | shrink {R T : LocRingSpC} {Z K : Set R.space} {A : FiniteIdeal R} {n : ℕ}
      (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
      (e : K ⊆ range i.val.base)
      (v : AdaptedResolution (i.val.base ⁻¹' Z) (A.pull i) n (i.val.base ⁻¹' K)) :
      AdaptedResolution Z A n K
  | blow {R T : LocRingSpC} {Z K W : Set R.space} {A : FiniteIdeal R} {n : ℕ}
      {π : T ⟶ R} (b : Stage π W) (a : AlongCenter A.ideal W n)
      (w : Respects R Z W)
      (v : AdaptedResolution (π.val.base ⁻¹' (Z ∪ W)) (A.up b a) n (π.val.base ⁻¹' K)) :
      AdaptedResolution Z A n K

namespace AdaptedResolution

theorem mono (u : AdaptedResolution Z A n K) (e : K₀ ⊆ K) (z : Z₀ ⊆ Z) :
    AdaptedResolution Z₀ A n K₀ := by
  induction u with
  | finish t => exact .finish (t.trans (compl_subset_compl.mpr e))
  | shrink i a _ ih => exact .shrink i (e.trans a) (ih (preimage_mono e) (preimage_mono z))
  | blow b a w _ ih =>
    exact .blow b a (Respects.mono w z)
      (ih (preimage_mono e) (preimage_mono (union_subset_union z Subset.rfl)))

theorem congr (u : AdaptedResolution Z A n K) (e : Equivalent A n B m) :
    AdaptedResolution Z B m K := by
  induction u with
  | finish t => exact .finish (e.loci.ge.trans t)
  | shrink i a _ ih =>
    exact .shrink i a (ih (e.tail (Route.chart_follow _ _ i) (Route.chart_follow _ _ i)))
  | blow b a w _ ih =>
    obtain ⟨D,⟨y,rfl⟩,_,f⟩ := e.compare (Route.blow_follow b a)
    exact .blow b y w (ih f)

end AdaptedResolution

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
