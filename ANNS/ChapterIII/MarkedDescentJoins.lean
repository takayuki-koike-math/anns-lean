module

public import ANNS.ChapterIII.MarkedClosePairContact

/-! # ANNS III.2.71–72. Adjoining the diagonal to the open comparisons for descent. -/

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

/-- Comparisons together with the equal pairs for descent on overlaps. -/
def Comparisons.Joins (Γ : Comparisons R) (i j : S ⟶ R) :=
  Γ.relates i j ∨ i = j

theorem Comparisons.Joins.precomp (e : Γ.Joins i₁ i₂) (q : L ⟶ S) :
    Γ.Joins (q ≫ i₁) (q ≫ i₂) :=
  e.imp (fun t => Γ.precomp t q) (congrArg (q ≫ ·))

theorem Comparisons.Joins.project (e : (Γ.carry π).Joins j₃ j₄) :
    Γ.Joins (j₃ ≫ π) (j₄ ≫ π) := e.imp_right (congrArg (· ≫ π))

theorem Comparisons.Joins.decompose (e : Γ.Joins i₁ i₂) (v : Γ.Generated) (t : Route i₂ k) :
    ∃ (L : LocRingSpC) (u w : L ⟶ R) (q : S ⟶ L),
      LocallyRingedSpace.IsOpenImmersion u.val ∧ LocallyRingedSpace.IsOpenImmersion w.val ∧
      Γ.Joins u w ∧ i₁ = q ≫ u ∧ i₂ = q ≫ w := by
  rcases e with e|rfl
  · obtain ⟨L,u,w,q,a,b,h,z⟩ := v e t
    exact ⟨L,u,w,q,a,b,Or.inl h,z⟩
  exact ⟨R,𝟙 _,𝟙 _,_,iso_open (Iso.refl R),iso_open (Iso.refl R),Or.inr rfl,
    (Category.comp_id _).symm,(Category.comp_id _).symm⟩

theorem Comparisons.Joins.keeps [LocallyRingedSpace.IsOpenImmersion i₁.val]
    [LocallyRingedSpace.IsOpenImmersion i₂.val] (e : Γ.Joins i₁ i₂) (a : Γ.Keeps A) :
    A.pull i₁ = A.pull i₂ := e.elim (fun v => a v) (congrArg A.pull)

theorem Comparisons.Joins.fixed [LocallyRingedSpace.IsOpenImmersion i₁.val]
    [LocallyRingedSpace.IsOpenImmersion i₂.val] (e : Γ.Joins i₁ i₂) (a : Γ.Fixed Z) :
    i₁.val.base ⁻¹' Z = i₂.val.base ⁻¹' Z :=
  e.elim (fun v => a v) (congrArg fun i : S ⟶ R => i.val.base ⁻¹' Z)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
