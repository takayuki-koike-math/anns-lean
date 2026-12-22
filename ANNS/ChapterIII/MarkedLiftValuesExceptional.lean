module

public import ANNS.ChapterIII.MarkedLiftValuesRecognize

/-! # ANNS III.2.71–72. Agreement of two morphisms in the blowup after dividing by one exceptional factor. -/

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

theorem congruent_panel (h : IsComplexManifold R) (b : Stage π Z)
    (r₁ : Route f' k)
    (c : Panel π (f.val.base z) a)
    (u : Q₀ ≤ maximalIdeal (LocalRing S z))
    (e : CongruentAt (f ≫ π) (f' ≫ π) z ((extendIdeal f (exceptional π Z)).atPoint z * Q₀)) :
    CongruentAt f f' z Q₀ := by
  have g := r₁.manifold (RegularCenter.manifold h b)
  have p : f.val.base z = c.map.val.base c.p := c.here.symm
  have v : (f ≫ π).val.base z = a.map.val.base (c.down.val.base c.p) :=
    (congrArg π.val.base p).trans (c.point c.p)
  have v' : (f' ≫ π).val.base z = a.map.val.base (c.down.val.base c.p) := e.point.symm.trans v
  have he : (extendIdeal f (exceptional π Z)).atPoint z =
      Ideal.span {chartTuple f z c.map c.p p c.key} := by
    apply chartTuple_ideal (a₀ := c.map) (p₁ := c.p) p
    rw [exceptional_reduced b h]
    exact c.factor_exceptional c.p
  have w (j : Fin (m+(n+1))) :
      chartTuple (f ≫ π) z a.map (c.down.val.base c.p) v j -
        chartTuple (f' ≫ π) z a.map (c.down.val.base c.p) v' j ∈
          Ideal.span {chartTuple f z c.map c.p p c.key} * Q₀ := by
    rw [← he]
    exact e.diff v v' _
  obtain ⟨t,r,s⟩ := (panel_tuple c p v).correct u w
  have a' (j) : S.germValue z (t j) = c.p.val j := by
    have H := (S.germValue_eq_zero z _).mpr (u (s j))
    rw [map_sub,chartTuple_value] at H
    exact (sub_eq_zero.mp H).symm
  have p' := (r₁.recognize_panel c b.over (example_2_31_i g) v' t r a').symm
  apply CongruentAt.of_tuple (a₀ := c.map) (p₁ := c.p) g p p'
  rw [(panel_tuple c p' v').unique r (r₁.regular_parameter (a₀ := c.map) (p₁ := c.p) (RegularCenter.manifold h b) p' c.key)]
  exact s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
