module

public import ANNS.ChapterIII.SamuelSaturationPower

/-! # ANNS III.2.71–72. The stalk ideal is exactly the saturation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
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

variable {e u : LocalRing R x} 
open Reduction

/-- On the complement of the exceptional divisor M, the ideal P already
cuts out B. This complement is dense even on the reduced subspace B. -/
structure StrictData (P B M : FiniteIdeal R) : Prop where
  reduced : vanishing R B.ideal.support = B.ideal
  inside : P ≤ B
  outside : ∀ x ∉ M.ideal.support, B.atPoint x = P.atPoint x
  dense : closure (B.ideal.support \ M.ideal.support) = B.ideal.support

namespace StrictData

theorem start (s : vanishing R A.ideal.support = A.ideal) : StrictData A A 1 := by
  refine ⟨s,le_rfl,fun _ _ => rfl,?_⟩
  rw [FiniteIdeal.support_one,sdiff_empty,A.ideal.closed.closure_eq]

theorem cancels (a : StrictData A B M) (h : IsComplexManifold R)
    (g : M.atPoint x = Ideal.span {e}) : Cancels (B.atPoint x) e :=
  cancel_on_dense h _ _ a.reduced a.dense g

theorem saturated (a : StrictData A B M) (h : IsComplexManifold R)
    (g : M.atPoint x = Ideal.span {e}) : Saturates (A.atPoint x) (B.atPoint x) e := by
  intro z
  constructor
  · refine power_into h A B M (fun y hy => (a.outside y hy).le) ?_
    rw [g]
    exact Ideal.mem_span_singleton_self e
  rintro ⟨n,t⟩
  exact (a.cancels h g).pow n _ (a.inside x t)

theorem lower (a : StrictData A B M) (h : IsComplexManifold R)
    (g : M.atPoint x = Ideal.span {e}) (z : LocalRing R x) (m : ℕ)
    (u : e^m * z ∈ A.atPoint x) : z ∈ B.atPoint x :=
  (a.saturated h g z).mpr ⟨m,u⟩

end StrictData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
