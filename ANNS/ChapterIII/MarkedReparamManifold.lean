module

public import ANNS.ChapterIII.MarkedReparamRestriction

/-! # ANNS III.2.71–72. Realization of a prescribed regular system of parameters on every smaller domain. -/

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

theorem parametrize (h : IsComplexManifold R) (d : ModeledAt R x (n+1))
    (s : Fin (n+1) → LocalRing R x)
    (e : maximalIdeal (LocalRing R x) = Ideal.span (range s)) :
    ∃ D : Opens (H (n+1)), (0 : H (n+1)) ∈ D ∧
      ∀ (Ω : Opens (H (n+1))) (o : Ω), o.val = 0 → Ω ≤ D →
        ∃ i : model Ω ⟶ R, LocallyRingedSpace.IsOpenImmersion i.val ∧
          ∃ a : i.val.base o = x, ∀ j, pointMap i o a (s j) = variableGerm o j := by
  let i := h.chart.identification.hom
  have hi : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  let f : LocalRing R x →+* LocalRing h.chart.atlas.object x := Pullback.sharp i x
  have t : maximalIdeal (LocalRing h.chart.atlas.object x) = Ideal.span (range (f ∘ s)) := by
    rw [Set.range_comp,← Ideal.map_span,← e]
    exact (map_maximalIdeal_of_surjective f (openStalk i x).surjective).symm
  obtain ⟨c,u⟩ := choose_coordinates (origin h (h.chart.dimension_iff.mpr d)) t
  refine ⟨⟨c.e.target,c.e.open_target⟩,c.target,fun Ω o ho hΩ => ?_⟩
  obtain ⟨j,a,v,w⟩ := restrict_center c ho (fun z => hΩ z.property)
  refine ⟨j ≫ i,inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (j.val ≫ i.val)),
    congrArg i.val.base v,fun l => ?_⟩
  rw [pointMap_comp j i o v rfl,RingHom.comp_apply]
  exact (congrArg (pointMap j o v) (u l).symm).trans (w l)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
