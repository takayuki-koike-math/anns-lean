module

public import ANNS.ChapterIII.SamuelPanelConditions

/-! # ANNS III.2.71–72. The positive tests suffice, and active points have the prescribed old ranks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1230000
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

abbrev rowCount (m k : ℕ) := Fintype.card (Cut (Fin m) k)

namespace Marker

variable (a : PresentationOfSize A m)
    (a₀ : Marker h Γ A H₀ k₀ (rowCount m k₀) M n) (a₁ : r.Follow M n N)
    (g₀ : (r.exceptionalProduct h).atPoint y = Ideal.span {ε})
    (u₀ : H₀ 1 = 0) (v₀ : Window (Fin m) H₀ k₀)
include a a₀ a₁ g₀ u₀ v₀

theorem at_iff [IsNoetherianRing (LocalRing R (π.val.base y))] :
    y ∈ locus N.ideal n ↔
      Checks (constants R (π.val.base y)) (A.atPoint (π.val.base y))
        H₀ k₀ (rowCount m k₀) (Pullback.sharp π y) ε (maximalIdeal (LocalRing T y)) := by
  rw [conditions a₀ a₁ g₀]
  obtain ⟨w⟩ := axes_at (a.pure (π.val.base y))
  exact ⟨And.right,fun c => ⟨Checks.first w le_rfl c v₀.positive u₀,c⟩⟩

theorem active (c : y ∈ locus N.ideal n) (b₀ : AtLeast (ranks A (π.val.base y)) H₀) :
    ∀ i, i ≤ k₀ → H₀ i = ranks A (π.val.base y) i := by
  let _ := ((corollary_2_5 h).2 (π.val.base y)).1
  obtain ⟨w⟩ := axes_at (a.pure (π.val.base y))
  have t₀ := (at_iff a a₀ a₁ g₀ u₀ v₀).mp c
  exact Checks.origin (w := w) le_rfl b₀ MonomialOrder.lex t₀

end Marker

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
