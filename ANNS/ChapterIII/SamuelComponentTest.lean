module

public import ANNS.ChapterIII.SamuelSaturateResolution
public import ANNS.ChapterIII.ParallelResolve

/-! # ANNS III.2.71–72. The compact connected component test without a local embedding condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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

variable {c₀ k₀ : ℕ} {ε : LocalRing T y}
variable {Δ₁ : Comparisons T} {Γ₁ : Comparisons S}
open MinimalAmbient
open Monomial Reduction Monomial.Separation Parallel

theorem finite_on_open
    (u : IsComplexSpace R) (v : Reduced R)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (c : IsCompact (singular T)) : FiniteResolution T :=
  compact_singular_resolution (space_out π u) (ReducedFunctions.reduced_open π v) c

/-- Right-hand side of the compact connected component test. -/
theorem component_test (u : IsComplexSpace R) (v : Reduced R) :
    ∀ U : Opens R.space, _root_.IsConnected (singular (R.restrict U)) →
      IsCompact (singular (R.restrict U)) → Parallel.Resolvable (R.restrict U) :=
  fun U _ c => Parallel.of_finite (finite_on_open u v (inclusion R U) c)

theorem compact_resolved (u : IsComplexSpace R) (v : Reduced R) (c : IsCompact (singular R)) :
    Parallel.Resolved R :=
  (Parallel.of_finite (compact_singular_resolution u v c)).complete u v

theorem compact_input (u : IsComplexSpace R) (v : Reduced R) (c : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) :=
  (compact_resolved u v c).input

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
