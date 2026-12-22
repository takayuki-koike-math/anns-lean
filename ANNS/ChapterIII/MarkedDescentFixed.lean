module

public import ANNS.ChapterIII.MarkedDescentPreimage

/-! # ANNS III.2.71–72. The descended center is invariant under every comparison. -/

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

namespace Bridges

theorem Covers.lift (c : ℬ.Covers Z) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (e : i.val.base z ∈ Z) :
    ∃ (L : LocRingSpC) (q : L ⟶ S) (j : L ⟶ T),
      LocallyRingedSpace.IsOpenImmersion q.val ∧ ℬ.part (q ≫ i) j ∧ z ∈ range q.val.base := by
  obtain ⟨O,a,b,v,t⟩ := c _ e
  let _ := ℬ.first v
  obtain ⟨L,p,⟨s⟩⟩ := inverse_image a i
  refine ⟨L,s.lift,p ≫ b,s.immersion,?_,s.above t⟩
  rw [s.comm]
  exact ℬ.restrict v p (open_square_other s)

theorem Agrees.fixed (c : ℬ.Covers Z) (v : ℬ.Agrees Γ Y) (p : Γ.Fixed Z)
    (e : ℬ.transfer Y ⊆ Z) : Γ.Fixed (ℬ.transfer Y) := by
  intro S i j hi hj w
  ext z
  by_cases hz : i.val.base z ∈ Z
  · have hz' : j.val.base z ∈ Z := (Set.ext_iff.mp (p w) z).mp hz
    obtain ⟨L,f,u,hf,a,x,rfl⟩ := c.lift i hz
    let _ := comp_open f j
    obtain ⟨O,q,u',hq,b,y,rfl⟩ := c.lift (f ≫ j) hz'
    have r := ℬ.restrict a q hq
    have t := v r b (Or.inl (Γ.precomp (Γ.precomp w f) q))
    have l := ((v.preimage r).trans t).trans (v.preimage b).symm
    exact Set.ext_iff.mp l y
  exact iff_of_false (fun h => hz (e h)) (fun h => hz ((Set.ext_iff.mp (p w) z).mpr (e h)))

end Bridges

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
