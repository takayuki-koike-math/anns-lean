module

public import ANNS.ChapterIII.MarkedGlobalContactPreserved

/-! # ANNS III.2.71–72. Global contact implies adapted resolution in dimension at most three for any simple initial boundary. -/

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

theorem Contact.adapted_boundary (c : Contact g A n M)
    (u : AdaptedMaximal d) (z : Simple R Z)
    (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    AdaptedResolution Z A (n+1) K :=
  SolvesWith.simple GlobalContact.preserved (GlobalContact.solve u) u z (GlobalContact.empty c)
    hd hc (Nat.succ_pos _)

theorem Contact.boundary_three (c : Contact g A n M) (z : Simple R Z)
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) :
    AdaptedResolution Z A (n+1) K := by
  apply c.adapted_boundary (d := 2) _ z _ hc
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact adapted_two
  simpa using hd

theorem SimpleEquation.power_three (g : IsComplexManifold R) (w : SimpleEquation M)
    (e : M ^ n ≤ A) (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 3)
    (hc : IsCompact K) (hn : 0 < n) : AdaptedResolution Z A n K := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact (w.contact_of_power g e).boundary_three z hd hc

theorem SimpleEquation.subscheme_three (g : IsComplexManifold R) (w : SimpleEquation M)
    (e : M ≤ A) (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 3)
    (hc : IsCompact K) : AdaptedResolution Z A 1 K :=
  w.power_three g (by rwa [pow_one]) z hd hc Nat.one_pos

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
