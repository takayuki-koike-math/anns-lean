module

public import ANNS.ChapterIII.SamuelPersistBasic

/-! # ANNS III.2.71–72. Where the auxiliary condition persists and where it disappears -/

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

variable {c₀ k₀ : ℕ} {ε : LocalRing T y}
variable {Δ₁ : Comparisons T} {Γ₁ : Comparisons S}
open MinimalAmbient

namespace Marker

variable (a : PresentationOfSize A m) (a' : PresentationOfSize D m)
    (a₀ : Marker h Γ A H₀ k₀ (rowCount m k₀) M n) (a₁ : r.Follow M n N)
    (s₁ : StrictData (A.pull π) D (r.exceptionalProduct h))
    (u₀ : H₀ 1 = 0) (v₀ : RankBounds A m H₀ k₀)
include a a' a₀ a₁ s₁ u₀ v₀

theorem high (p₀ : PersistsHigh) : locus N.ideal n ⊆ locus D.ideal 2 := by
  intro y c
  let _ := ((corollary_2_5 h).2 (π.val.base y)).1
  let _ := ((corollary_2_5 a'.manifold).2 y).1
  obtain ⟨w⟩ := axes_at (a.pure (π.val.base y))
  obtain ⟨w₁⟩ := axes_at (a'.pure y)
  obtain ⟨ε,g₀,q₀⟩ := passage_at h s₁ y
  have e := v₀.exact_at _ (active a a₀ a₁ g₀ u₀ v₀.window c (v₀.lower _))
  have t₀ := (at_iff a a₀ a₁ g₀ u₀ v₀.window).mp c
  exact p₀.apply w w₁ q₀ v₀.window u₀ e (Checks.threshold w le_rfl t₀)

theorem next (c : locus N.ideal n ⊆ Xᶜ) : ∀ y ∈ X, Better (ranks D y) H₀ :=
  fun _ e => improves a a' a₀ a₁ s₁ v₀.window (v₀.lower _) u₀ fun f => c f e

end Marker

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
