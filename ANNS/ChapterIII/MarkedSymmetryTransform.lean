module

public import ANNS.ChapterIII.MarkedSymmetryGenerated

/-! # ANNS III.2.71–72. Pullbacks, controlled transforms and labelled boundaries for carried comparisons. -/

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

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}

namespace Comparisons

theorem Fixed.along (v : Γ.Fixed Z) (e : Γ.Generated) (w : Γ.relates i₁ i₂)
    (r : Route i₂ d) : i₁.val.base ⁻¹' Z = i₂.val.base ⁻¹' Z := by
  obtain ⟨L,i,j,q,hi,hj,a,rfl,rfl⟩ := e w r
  exact congrArg (fun W : Set L.space => q.val.base ⁻¹' W) (v a)

theorem Keeps.along (v : Γ.Keeps A) (e : Γ.Generated) (w : Γ.relates i₁ i₂)
    (r : Route i₂ d) : A.pull i₁ = A.pull i₂ := by
  obtain ⟨L,i,j,q,hi,hj,a,rfl,rfl⟩ := e w r
  rw [FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,v a]

theorem Fixed.carry (v : Γ.Fixed Z) (e : Γ.Generated) (r : Route π k) :
    (Γ.carry π).Fixed (π.val.base ⁻¹' Z) := by
  intro S f g _ _ w
  exact v.along e w (r.comp (Route.chart g))

theorem Keeps.pull (v : Γ.Keeps A) (e : Γ.Generated) (r : Route π k) :
    (Γ.carry π).Keeps (A.pull π) := by
  intro S f g _ _ w
  rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp]
  exact v.along e w (r.comp (Route.chart g))

theorem Labels.pull (v : Γ.Labels ℱ) (e : Γ.Generated) (r : Route π k) :
    (Γ.carry π).Labels (inverse π ℱ) :=
  fun i => Fixed.carry (v i) e r

theorem Keeps.up (v : Γ.Keeps A) (e : Γ.Generated) (h : IsComplexManifold R)
    (b : Stage π Z) (p : Γ.Fixed Z) (a : AlongCenter A.ideal Z n) :
    (Γ.carry π).Keeps (A.up b a) := by
  intro S f g _ _ w
  let t := (Route.blow b).comp (Route.chart g)
  exact same_control h b (p.along e w t) a a (v.along e w t)

theorem Labels.after_blow (v : Γ.Labels ℱ) (e : Γ.Generated)
    (b : Stage π Z) (p : Γ.Fixed Z) :
    (Γ.carry π).Labels (after π ℱ Z) := by
  intro i S f g _ _ w
  let t := (Route.blow b).comp (Route.chart g)
  exact congrFun (same_after (f := f) (f' := g) (π := π) (ℱ := ℱ)
    (p.along e w t) (funext fun j => Fixed.along (v j) e w t)) i

end Comparisons

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
