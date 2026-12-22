module

public import ANNS.ChapterIII.MarkedEquivariantContinue

/-! # ANNS III.2.71–72. Concatenation for dominated marked ideals and residual unit factors. -/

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
variable {Γ₀ : Comparisons S}

namespace EquivariantResolution

theorem bind (u : EquivariantResolution Γ Z A n K) (g : IsComplexManifold R)
    (a₀ : Γ.Generated) (z : FixedBoundary Γ Z) (hc : IsCompact K)
    (d : Dominates A n B m) (v : Continue Γ g Z A n B m K) :
    EquivariantResolution Γ Z B m K := by
  induction u with
  | finish a => exact Continue.finish v a₀ z hc a
  | @shrink R T Γ Z K A n i hi e _ ih =>
    have f := Route.chart_follow A n i
    have p := Route.chart_follow B m i
    have w : Continue (Γ.carry i) ((Route.chart i).manifold g) ((Route.chart i).boundary g Z)
        (A.pull i) n (B.pull i) m (i.val.base ⁻¹' K) := Continue.next (r := .chart i) v True.intro f p
    rw [Route.boundary_chart] at w
    exact shrink i e (ih _ (a₀.chart i) (z.pull a₀ i)
      (compact_preimage_open i e hc) (Dominates.tail d f p) w)
  | @blow R T Γ Z K W A n π b a w y _ ih =>
    have f := Route.blow_follow b a
    obtain ⟨D,⟨t,rfl⟩,_⟩ := d f
    have p := Route.blow_follow b t
    have l : Continue (Γ.carry π) ((Route.blow b).manifold g) ((Route.blow b).boundary g Z)
        (A.up b a) n (B.up b t) m (π.val.base ⁻¹' K) := Continue.next (r := .blow b) v y f p
    rw [Route.boundary_blow] at l
    exact blow b t w y (ih _ (a₀.blow g b y) (z.next a₀ b w y)
      (b.over.proper.isCompact_preimage hc) (Dominates.tail d f p) l)

end EquivariantResolution

theorem EquivariantResolution.mul_unit (u : EquivariantResolution Γ Z A n K)
    (g : IsComplexManifold R) (l : Γ.Generated)
    (z : FixedBoundary Γ Z) (hc : IsCompact K)
    (e : ∀ x ∈ K, x ∈ locus (A * B).ideal n → B.atPoint x = ⊤) :
    EquivariantResolution Γ Z (A*B) n K := by
  apply u.bind g l z hc (Dominates.product_left B)
  intro T π k r E _ f t _ _
  obtain ⟨D,p,v⟩ := f
  rw [t.unique (p.multiply B)]
  apply finish
  have a : π.val.base '' locus D.ideal n ⊆ Kᶜ := by rw [v,image_empty]; exact empty_subset _
  exact fun y hy => projected_unit g p e a ⟨y,hy,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
