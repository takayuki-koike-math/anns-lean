module

public import ANNS.ChapterIII.MarkedSymmetrySquare

/-! # ANNS III.2.71–72. Open generation persists along any open restriction or invariant smooth blowup. -/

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

theorem Generated.blow (e : Γ.Generated) (h : IsComplexManifold R) (b : Stage π Z)
    (v : Γ.Fixed Z) : (Γ.carry π).Generated := by
  intro S f f' k w r
  obtain ⟨L,i,j,p,hi,hj,m,l,t⟩ := e w ((Route.blow b).comp r)
  obtain ⟨O,q,⟨u⟩,⟨u'⟩⟩ := common_squares b i j (v m)
  obtain ⟨g,hg,hq⟩ := factor_squares u l
  refine ⟨O,u.lift,u'.lift,g,u.immersion,u'.immersion,?_,hg.symm,?_⟩
  · change Γ.relates (u.lift ≫ π) (u'.lift ≫ π)
    rw [u.comm,u'.comm]
    exact Γ.precomp m q
  · symm
    apply r.cancel_stage h b
    rw [Category.assoc,u'.comm,← Category.assoc,hq,t]

end Comparisons


theorem Comparisons.Generated.chart (e : Γ.Generated)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] : (Γ.carry π).Generated := by
  intro S f f' k w r
  obtain ⟨L,i,j,p,hi,hj,m,l,t⟩ := e w ((Route.chart π).comp r)
  let U := pre i (imageOpen π ⊤) ⊓ pre j (imageOpen π ⊤)
  let q := inclusion L U
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ i).val := comp_open q i
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ j).val := comp_open q j
  obtain ⟨u,hu,a⟩ := sub_open (q ≫ i) π (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,_,e⟩ := x.property.1
    exact ⟨l,e⟩)
  obtain ⟨v,hv,b⟩ := sub_open (q ≫ j) π (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,_,e⟩ := x.property.2
    exact ⟨l,e⟩)
  have hr : range p.val.base ⊆ range q.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨f.val.base z,trivial,map_comp _ _ l z⟩,⟨f'.val.base z,trivial,map_comp _ _ t z⟩⟩
  let g := OpenLift.factor q p hr
  have hg : g ≫ q = p := OpenLift.factor_comp _ _ _
  have := OpenLift.mono π
  refine ⟨L.restrict U,u,v,g,hu,hv,?_,?_,?_⟩
  · change Γ.relates (u ≫ π) (v ≫ π)
    rw [a,b]
    exact Γ.precomp m q
  · apply (cancel_mono π).mp
    rw [Category.assoc,a,← Category.assoc,hg,l]
  · apply (cancel_mono π).mp
    rw [Category.assoc,b,← Category.assoc,hg,t]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
