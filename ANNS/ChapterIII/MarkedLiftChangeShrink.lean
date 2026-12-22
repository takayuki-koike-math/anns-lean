module

public import ANNS.ChapterIII.MarkedLiftChangeBlow

/-! # ANNS III.2.71–72. Local lifting of both sides of a comparison into one smaller open chart. -/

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

theorem common_chart (π : T ⟶ R) [hp : LocallyRingedSpace.IsOpenImmersion π.val]
    (i j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val]
    (v : i.val.base z = π.val.base y) (w : j.val.base z = π.val.base y) :
    ∃ (L : LocRingSpC) (q : L ⟶ S) (p : L.space) (s t : L ⟶ T),
      LocallyRingedSpace.IsOpenImmersion q.val ∧ q.val.base p = z ∧
      LocallyRingedSpace.IsOpenImmersion s.val ∧ LocallyRingedSpace.IsOpenImmersion t.val ∧
      s ≫ π = q ≫ i ∧ t ≫ π = q ≫ j ∧ s.val.base p = y ∧ t.val.base p = y := by
  let U := pre i (imageOpen π ⊤) ⊓ pre j (imageOpen π ⊤)
  let q := inclusion S U
  let p : (S.restrict U).space := ⟨z,⟨y,trivial,v.symm⟩,⟨y,trivial,w.symm⟩⟩
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ i).val := comp_open q i
  have : LocallyRingedSpace.IsOpenImmersion (q ≫ j).val := comp_open q j
  obtain ⟨s,hs,es⟩ := sub_open (q ≫ i) π (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,_,e⟩ := x.property.1
    exact ⟨l,e⟩)
  obtain ⟨t,ht,et⟩ := sub_open (q ≫ j) π (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,_,e⟩ := x.property.2
    exact ⟨l,e⟩)
  exact ⟨S.restrict U,q,p,s,t,inferInstance,rfl,hs,ht,es,et,
    hp.base_open.injective ((map_comp _ _ es p).trans v),
    hp.base_open.injective ((map_comp _ _ et p).trans w)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
