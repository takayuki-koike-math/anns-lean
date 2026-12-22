module

public import ANNS.ChapterIII.MarkedLiftChangeFamily

/-! # ANNS III.2.71–72. A local comparison above every point in the controlled support after any permissible sequence. -/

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
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

theorem EquationChange.sequence (h : IsComplexManifold R)
    (c : EquationChange A C B M H₁ ℱ (π.val.base y))
    (a : r.Follow A n D) (u : r.Follow C m C₁) (w : r.Follow B 1 E)
    (p : r.Follow M 1 N) (q : r.Follow H₁ 1 H₂)
    (hy : y ∈ E.ideal.support) :
    ∃ c' : EquationChange D C₁ E N H₂ (r.family ℱ) y, ∃ d : c'.space ⟶ c.space,
      c'.left ≫ π = d ≫ c.left ∧ c'.right ≫ π = d ≫ c.right := by
  induction r generalizing ι with
  | chart i =>
    rw [show D = A.pull i from a,
      show C₁ = C.pull i from u,show E = B.pull i from w,
      show N = M.pull i from p,show H₂ = H₁.pull i from q]
    exact c.chart h i
  | blow b =>
    obtain ⟨l,rfl⟩ := a
    obtain ⟨t,rfl⟩ := u
    obtain ⟨v,rfl⟩ := w
    obtain ⟨i,rfl⟩ := p
    obtain ⟨j,rfl⟩ := q
    exact c.blow h b l t v i j hy
  | @comp R T S π ρ k d r s ih il =>
    obtain ⟨D₀,a₀,a₁⟩ := a
    obtain ⟨C₀,u₀,u₁⟩ := u
    obtain ⟨E₀,w₀,w₁⟩ := w
    obtain ⟨N₀,p₀,p₁⟩ := p
    obtain ⟨H₀,q₀,q₁⟩ := q
    obtain ⟨l,j,e,t⟩ := ih (y := ρ.val.base y) h c a₀ u₀ w₀ p₀ q₀
      (w₁.support_sub (r.manifold h) hy)
    obtain ⟨l',j',e',t'⟩ := il (r.manifold h) l a₁ u₁ w₁ p₁ q₁ hy
    refine ⟨l',j' ≫ j,?_,?_⟩
    · rw [← Category.assoc,e',Category.assoc,e,Category.assoc]
    · rw [← Category.assoc,t',Category.assoc,t,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
