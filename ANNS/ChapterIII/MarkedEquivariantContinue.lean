module

public import ANNS.ChapterIII.MarkedEquivariantResolution

/-! # ANNS III.2.71–72. Continuation after a marked ideal has been cleared equivariantly. -/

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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {Γ₀ : Comparisons S}

namespace EquivariantResolution

def Continue (Γ : Comparisons R) (g : IsComplexManifold R) (Z : Set R.space)
    (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m : ℕ) (K : Set R.space) : Prop :=
  ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {r : Route π k} {E : FiniteIdeal T},
    r.Invariant Γ → r.Ends A n ∅ → r.Follow B m E →
      FixedBoundary (Γ.carry π) (r.boundary g Z) → IsCompact (π.val.base ⁻¹' K) →
      EquivariantResolution (Γ.carry π) (r.boundary g Z) E m (π.val.base ⁻¹' K)

theorem Continue.next (v : Continue Γ g Z A n B m K) (p : r.Invariant Γ)
    (a : r.Follow A n D) (b : r.Follow B m E) :
    Continue (Γ.carry π) (r.manifold g) (r.boundary g Z) D n E m (π.val.base ⁻¹' K) := by
  intro S ρ d s F q f t z hc
  have h := v (Route.Invariant.comp p q) (a.continue_iff.mpr f) (b.comp t)
  rw [Route.boundary_comp,← Comparisons.carry_comp] at h
  exact h z hc

theorem Continue.finish (v : Continue Γ g Z A n B m K) (l : Γ.Generated)
    (z : FixedBoundary Γ Z) (hc : IsCompact K) (e : locus A.ideal n ⊆ Kᶜ) :
    EquivariantResolution Γ Z B m K := by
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
  have b := v (r := .chart i) True.intro t (Route.chart_follow B m i)
  rw [Route.boundary_chart] at b
  exact b (z.pull l i) (compact_preimage_open i hi hc)

end EquivariantResolution

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
