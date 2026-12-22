module

public import ANNS.ChapterIII.MarkedAdaptedLabels

/-! # ANNS III.2.71–72. Continuing with a second marked ideal on a terminal neighborhood. -/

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

namespace AdaptedResolution

def Continue (g : IsComplexManifold R) (Z : Set R.space)
    (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m : ℕ) (K : Set R.space) : Prop :=
  ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {r : Route π k} {E : FiniteIdeal T},
    r.Ends A n ∅ → r.Follow B m E → Labelled T (r.boundary g Z) →
      IsCompact (π.val.base ⁻¹' K) →
      AdaptedResolution (r.boundary g Z) E m (π.val.base ⁻¹' K)

theorem Continue.next (v : Continue g Z A n B m K) (a : r.Follow A n D)
    (b : r.Follow B m E) :
    Continue (r.manifold g) (r.boundary g Z) D n E m (π.val.base ⁻¹' K) := by
  intro S ρ d s F f p z hc
  have h := v (a.continue_iff.mpr f) (b.comp p)
  rw [Route.boundary_comp] at h
  exact h z hc

theorem Continue.finish (v : Continue g Z A n B m K) (z : Labelled R Z)
    (hc : IsCompact K) (e : locus A.ideal n ⊆ Kᶜ) : AdaptedResolution Z B m K := by
  let U : Opens R.space := ⟨_,(analytic_closed (analytic_locus g A.finite n)).isOpen_compl⟩
  let i := inclusion R U
  have hi : K ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact fun _ hx hy => e hy hx
  have t : (Route.chart i).Ends A n ∅ := by
    refine ⟨_,Route.chart_follow A n i,?_⟩
    rw [A.locus_pull,eq_empty_iff_forall_notMem]
    exact fun y hy => y.property hy
  apply shrink i hi
  have b := v t (Route.chart_follow B m i)
  rw [Route.boundary_chart] at b
  exact b (z.pull i) (compact_preimage_open i hi hc)

end AdaptedResolution

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
