module

public import ANNS.ChapterIII.SamuelMixResolve

/-! # ANNS III.2.71–72. Resolving the invariant marker of the differential minor conditions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 865000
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

variable {V₀ : ι → FiniteIdeal R} {d₁ : ι → ℕ} {s₀ : Finset ι}

def testSheaf (h : IsComplexManifold R) (A : FiniteIdeal R) {H₀ : ℕ → ℕ} {k c₀ : ℕ}
    (i : Tests H₀ k c₀) := minorSheaf h A k i.1.val i.2.val

abbrev Marker (h : IsComplexManifold R) (Γ : Comparisons R) (A : FiniteIdeal R)
    (H₀ : ℕ → ℕ) (k c₀ : ℕ) (M : FiniteIdeal R) (n : ℕ) : Prop :=
  Mixture Γ A (testSheaf h A : Tests H₀ k c₀ → _) mark Finset.univ M n

theorem marker (h : IsComplexManifold R) (a : Γ.Keeps A) (p : Dense A.ideal.supportᶜ)
    (H₀ : ℕ → ℕ) (k c₀ : ℕ) :
    ∃ (M : FiniteIdeal R) (n : ℕ), Marker h Γ A H₀ k c₀ M n :=
  mixture h a p (fun _ => minorSheaf_kept h a _ _ _) mark_pos _

theorem resolve_marker (h : IsComplexManifold R) (g : Γ.Generated)
    (a : Γ.Keeps A) (p : Dense A.ideal.supportᶜ) (c : IsCompact K)
    (H₀ : ℕ → ℕ) (k c₀ : ℕ) :
    ∃ (M : FiniteIdeal R) (n : ℕ), Marker h Γ A H₀ k c₀ M n ∧
      EquivariantResolution Γ ∅ M n K := by
  obtain ⟨M,n,v⟩ := marker h a p H₀ k c₀
  exact ⟨M,n,v,v.resolve g (FixedBoundary.empty Γ h) c⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
