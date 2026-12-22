module

public import ANNS.ChapterIII.SamuelDescendingCompact

/-! # ANNS III.2.71–72. Simultaneous analytic conditions on compact sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {E₀ : ℕ → Set R.space} {Z₁ : Set R.space}

/-- No monotonicity is required of the original tests. -/
theorem uniform_tests (a : IsComplexSpace R) (h : ∀ i, AnalyticSubset R (E₀ i))
    (c : IsCompact K) :
    ∃ k, K ⊆ interior {x | (∀ i, i ≤ k → x ∈ E₀ i) → ∀ i, x ∈ E₀ i} := by
  let Q (k : ℕ) := {x | ∀ i, i ≤ k → x ∈ E₀ i}
  have e : Antitone Q := fun _ _ l _ hx i hi => hx i (hi.trans l)
  obtain ⟨k,u⟩ := stable_compact a (analytic_through a h) e c
  exact ⟨k,u.trans (interior_mono fun _ hx b j => hx b j j le_rfl)⟩

theorem analytic_tests (a : IsComplexSpace R) (h : ∀ i, AnalyticSubset R (E₀ i)) :
    AnalyticSubset R {x | ∀ i, x ∈ E₀ i} := by
  apply Branches.analytic_all.mpr
  intro x
  obtain ⟨k,l⟩ := uniform_tests a h (isCompact_singleton (x := x))
  have w := mem_interior_iff_mem_nhds.mp (l (mem_singleton x))
  have t : setGerm R x {x | ∀ i, x ∈ E₀ i} =
      setGerm R x {x | ∀ i, i ≤ k → x ∈ E₀ i} := by
    apply setGerm_eq.mpr
    filter_upwards [w] with y hy
    exact ⟨fun e i _ => e i,hy⟩
  rw [t]
  exact Branches.analytic_germ (analytic_through a h k) x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
