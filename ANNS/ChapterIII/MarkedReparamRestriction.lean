module

public import ANNS.ChapterIII.MarkedReparamCoordinates

/-! # ANNS III.2.71–72. Restriction of centered charts with prescribed pullbacks on germs. -/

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
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

theorem restrict_center (c : Center M₀ p₀ n) (ho : o.val = 0)
    (u : ∀ z : Ω₀, z.val ∈ c.e.target) :
    ∃ i : model Ω₀ ⟶ M₀.object, LocallyRingedSpace.IsOpenImmersion i.val ∧
      ∃ a : i.val.base o = p₀, ∀ j, pointMap i o a (coordinate c j) = variableGerm o j := by
  let Δ := target (show Chart X₀ from ⟨n+1,c.e⟩)
  let f := Equiv.refl (Fin (n+1))
  have he (z : Ω₀) : Monomial.shift f 0 z.val = z.val := by
    funext k
    simp [Monomial.shift,f]
  have ht (z : Ω₀) : Monomial.shift f 0 z.val ∈ Δ := (he z).symm ▸ u z
  let v := chartMap f 0 ht
  let w : model Δ ⟶ M₀.object := morphism (param_regular c.admitted)
  have hv (z : Ω₀) : (show Δ from v.val.base z).val = z.val :=
    (chartMap_base f 0 ht z).trans (he z)
  have hw (z : Ω₀) : (v ≫ w).val.base z = c.e.symm z.val :=
    congrArg c.e.symm (hv z)
  have ha : (v ≫ w).val.base o = p₀ := by rw [hw,ho,← c.zero,c.e.left_inv c.mem]
  have a : LocallyRingedSpace.IsOpenImmersion v.val := chartMap_open f 0 ht
  have b : LocallyRingedSpace.IsOpenImmersion w.val := param_open c.admitted
  refine ⟨v ≫ w,inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (v.val ≫ w.val)),
    ha,pull_coordinate c _ _ ?_⟩
  intro z
  rw [hw,c.e.right_inv (u z)]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
