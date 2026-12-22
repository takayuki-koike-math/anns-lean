module

public import ANNS.ChapterIII.MarkedDescentLocus

/-! # ANNS III.2.71–72. The image union restricts exactly to the prescribed subset on every chart. -/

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

theorem open_square_other {a : S ⟶ R} {b : T ⟶ R}
    [LocallyRingedSpace.IsOpenImmersion a.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (c : Square a q b) : LocallyRingedSpace.IsOpenImmersion q.val := by
  apply open_of_comp (i := a)
  rw [← c.comm]
  exact comp_open c.lift b

theorem Bridges.Agrees.preimage (v : ℬ.Agrees Γ Y) (u : ℬ.part i₁ j₀) :
    i₁.val.base ⁻¹' ℬ.transfer Y = j₀.val.base ⁻¹' Y := by
  let _ := ℬ.first u
  ext z
  constructor
  · rintro ⟨P,a,b,w,y,hy,t⟩
    let _ := ℬ.first w
    obtain ⟨O,p,⟨c⟩⟩ := inverse_image a i₁
    obtain ⟨s,hs⟩ := c.above (x := z) ⟨y,hy⟩
    have e : p.val.base s = y := (embedding a).injective (by rw [← c.point s,hs,hy])
    have h := v (ℬ.restrict u c.lift c.immersion) (ℬ.restrict w p (open_square_other c))
      (Or.inr c.comm)
    have r : b.val.base (p.val.base s) ∈ Y := e.symm ▸ t
    have k := (Set.ext_iff.mp h s).mpr r
    change j₀.val.base (c.lift.val.base s) ∈ Y at k
    rwa [hs] at k
  exact fun h => Bridges.mem_transfer u h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
