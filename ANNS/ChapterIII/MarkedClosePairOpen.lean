module

public import ANNS.ChapterIII.MarkedClosePairDefs

/-! # ANNS III.2.71–72. Lifting differential congruence and restricting the comparison to an open part. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen

theorem ClosePair.above (c : ClosePair h A n x) (a : r.Follow A (n+1) D)
    (f g : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion f.val]
    [LocallyRingedSpace.IsOpenImmersion g.val] (p : S ⟶ c.space)
    (l : f ≫ π = p ≫ c.left) (u : g ≫ π = p ≫ c.right) :
    AgreeOn f g ((D.derived (r.manifold h) n).pull f) ∧
      AgreeOn g f ((D.derived (r.manifold h) n).pull g) := by
  constructor
  · exact AgreeOn.derivative h a (.chart g)
      (fixed_along_pair p u l c.nearLeft.symm).symm
  exact AgreeOn.derivative h a (.chart f)
    (fixed_along_pair p l u c.nearRight.symm).symm

theorem ClosePair.chart (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (c : ClosePair h A n (π.val.base y)) :
    ∃ c' : ClosePair (OpenRestriction.manifold π h) (A.pull π) n y, ∃ q : c'.space ⟶ c.space,
      c'.left ≫ π = q ≫ c.left ∧ c'.right ≫ π = q ≫ c.right := by
  obtain ⟨L,q,p,s,t,_,_,hs,ht,v,w,r,u⟩ := common_chart π c.left c.right c.lPoint c.rPoint
  obtain ⟨d,e⟩ := c.above (Route.chart_follow A (n+1) π) s t q v w
  exact ⟨⟨L,s,t,p,hs,ht,r,u,d,e⟩,q,v,w⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
