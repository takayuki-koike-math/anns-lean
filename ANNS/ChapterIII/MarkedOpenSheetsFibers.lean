module

public import ANNS.ChapterIII.MarkedOpenSheetsLift

/-! # ANNS III.2.71–72. The lifted local isomorphism is the set-theoretic fiber product on points. -/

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
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
open Reduction
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {c : T ⟶ R} {P₀ : Set T.space}
open Monomial.Separation
variable {q₁ : S ⟶ L} {θ : O ⟶ O₁} {y₁ y₂ : T.space} {z₁ z₂ : S.space}
    {o : L.space}

namespace OpenSheets.Lift

theorem local_iso (v : Lift π l ρ Z q₁) : OpenSheets q₁ := by
  intro z
  obtain ⟨N,i,hi,hj,e⟩ := v.cover (ρ.val.base z)
  obtain ⟨P,p,⟨s⟩⟩ := inverse_image i ρ
  obtain ⟨u,t⟩ := v.square s
  refine ⟨P,s.lift,s.immersion,?_,s.above e⟩
  rw [t]
  exact u.immersion

theorem point (v : Lift π l ρ Z q₁) (e : π.val.base y = l.val.base o) :
    ∃ z : S.space, ρ.val.base z = y ∧ q₁.val.base z = o := by
  obtain ⟨N,i,hi,hj,r,rfl⟩ := v.cover y
  obtain ⟨P,p,⟨s⟩⟩ := inverse_image i ρ
  obtain ⟨u,t⟩ := v.square s
  obtain ⟨a,ha⟩ := u.above (x := o) ⟨r,e⟩
  have g : p.val.base a = r :=
    (embedding (i ≫ π)).injective ((u.point a).symm.trans (by rw [ha]; exact e.symm))
  exact ⟨s.lift.val.base a,(s.point a).trans (congrArg i.val.base g),
    (map_comp _ _ t a).trans ha⟩

theorem unique (v : Lift π l ρ Z q₁) (e : ρ.val.base z₁ = ρ.val.base z₂)
    (f : q₁.val.base z₁ = q₁.val.base z₂) : z₁ = z₂ := by
  obtain ⟨N,i,hi,hj,m⟩ := v.cover (ρ.val.base z₁)
  obtain ⟨P,p,⟨s⟩⟩ := inverse_image i ρ
  obtain ⟨u,t⟩ := v.square s
  obtain ⟨x,rfl⟩ := s.above m
  obtain ⟨y,rfl⟩ := s.above (x := z₂) (e ▸ m)
  have z : x = y := (embedding u.lift).injective
    ((map_comp _ _ t x).symm.trans (f.trans (map_comp _ _ t y)))
  rw [z]

end OpenSheets.Lift

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
