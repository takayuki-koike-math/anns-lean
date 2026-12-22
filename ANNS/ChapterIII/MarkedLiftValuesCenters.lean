module

public import ANNS.ChapterIII.MarkedLiftValuesSequence

/-! # ANNS III.2.71–72. A lifted contact comparison fixes every subsequent permissible center pointwise. -/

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

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
    {z : S.space} {f f' : S ⟶ T} {Q₀ : Ideal (LocalRing S z)}

variable [LocallyRingedSpace.IsOpenImmersion f.val]
    [LocallyRingedSpace.IsOpenImmersion f'.val]

theorem EquationChange.after_sequence
    (a : r.Follow A (n+1) D)
    (c : EquationChange B C (A.derived h n) M H₁ ℱ x)
    (q : S ⟶ c.space) (v : f ≫ π = q ≫ c.left) (w : f' ≫ π = q ≫ c.right) :
    AgreeOn f f' ((D.derived (r.manifold h) n).pull f) ∧
    AgreeOn f f' ((D.derived (r.manifold h) n).pull f') := by
  have t := c.fixed.restrict q
  rw [← FiniteIdeal.pull_comp,← v,← w] at t
  have u : (A.derived h n).pull (f ≫ π) = (A.derived h n).pull (f' ≫ π) := by
    rw [v,w,FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,c.last]
  refine ⟨?_,(t.symm.derivative h a (Route.chart f)).symm⟩
  rw [← u] at t
  exact t.derivative h a (Route.chart f')

theorem EquationChange.same_centers
    (a : r.Follow A (n+1) D)
    (c : EquationChange B C (A.derived h n) M H₁ ℱ x)
    (q : S ⟶ c.space) (v : f ≫ π = q ≫ c.left) (w : f' ≫ π = q ≫ c.right)
    (p : Y ⊆ locus D.ideal (n+1)) :
    f.val.base ⁻¹' Y = f'.val.base ⁻¹' Y ∧
      Set.EqOn f.val.base f'.val.base (f.val.base ⁻¹' Y) := by
  obtain ⟨u₁,u₂⟩ := c.after_sequence a q v w
  have l {i : S ⟶ T} : i.val.base ⁻¹' Y ⊆ ((D.derived (r.manifold h) n).pull i).ideal.support := by
    rw [FiniteIdeal.support_pull,FiniteIdeal.derived_support]
    exact preimage_mono p
  have he : Set.EqOn f.val.base f'.val.base (f.val.base ⁻¹' Y) :=
    fun z hz => (u₁ z (l hz)).point
  have he' : Set.EqOn f'.val.base f.val.base (f'.val.base ⁻¹' Y) :=
    fun z hz => (u₂ z (l hz)).point.symm
  exact ⟨le_antisymm
    (fun z hz => show f'.val.base z ∈ Y from he hz ▸ (show f.val.base z ∈ Y from hz))
    (fun z hz => show f.val.base z ∈ Y from he' hz ▸ (show f'.val.base z ∈ Y from hz)),he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
