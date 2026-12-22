module

public import ANNS.ChapterIII.SamuelPersistStep
public import ANNS.ChapterIII.MarkedLoweringFinite

/-! # ANNS III.2.71–72. Reduction of finite resolution to the local order-two assertion -/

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

theorem PersistsHigh.from_profile (p₀ : PersistsHigh) (t : Realized (Fin m) H₀) :
    FromProfile m H₀ := by
  refine Realized.induction (C := FromProfile m) t ?_
  intro H _ ih
  apply p₀.step
  intro T D Δ X a g z c u
  by_cases j : X.Nonempty
  · obtain ⟨H',v,l,y,hy,e⟩ := minimum a c j
    have q : Better H' H := e ▸ u y hy
    exact ih H' v q a g z c l
  · exact .finish fun y _ hy => j ⟨y,hy⟩

theorem PersistsHigh.embedded (p₀ : PersistsHigh)
    (a : PresentationOfSize A m) (g₀ : Γ.Generated) (z : Γ.Keeps A)
    (c : IsCompact K) : Lowering Γ A K := by
  by_cases j : K.Nonempty
  · obtain ⟨H,v,l,_⟩ := minimum a c j
    exact p₀.from_profile v a g₀ z c l
  · exact .finish fun x _ hx => j ⟨x,hx⟩

theorem PersistsHigh.strong (p₀ : PersistsHigh) : StrongLowering :=
  fun {_ _ _ _} a c =>
    p₀.embedded a (Comparisons.generated_matching _ _) (Comparisons.keeps_matching _ _) c

open Monomial Reduction Monomial.Separation Parallel

theorem PersistsHigh.finite (p₀ : PersistsHigh)
    (u : IsComplexSpace R) (v : Reduced R) (c : IsCompact (singular R)) :
    FiniteResolution R := StrongLowering.finite (PersistsHigh.strong p₀) u v c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
