module

public import ANNS.ChapterIII.MarkedSurfaceBoundAway

/-! # ANNS III.2.71–72. Closed union of the nondivisorial components of a smooth centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

def higher (R : LocRingSpC) (Z : Set R.space) : Set R.space :=
  {x | x ∈ Z ∧ Codimension.atPoint R Z x ≠ 1}

theorem codim_chart (g : IsComplexManifold R) (w : Smooth R Z)
    (p : (vanishing R Z).base) :
    Codimension.atPoint R Z p.val =
      g.chart.dimension p.val - (smooth_object g w).chart.dimension p := by
  rw [Codimension.atPoint,ambient,Codimension.inside,← closed_germ Z p,
    local_modeled g.chart,local_modeled (smooth_object g w).chart,natDim_nat,natDim_nat]

theorem higher_closed (g : IsComplexManifold R) (w : Smooth R Z) :
    IsClosed (higher R Z) := by
  let I := vanishing R Z
  let H := {p : I.base | Codimension.atPoint R Z p.val ≠ 1}
  have hw : IsClosed H := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro p hp
    filter_upwards [(smooth_object g w).chart.dimension_locallyConstant.eventually_eq p,
      (continuous_subtypeVal.continuousAt (x := p)).eventually
        (g.chart.dimension_locallyConstant.eventually_eq p.val)] with q h₁ h₂
    intro hq
    apply hp
    change Codimension.atPoint R Z _ ≠ 1 at hq ⊢
    rwa [codim_chart g w q,h₁,h₂,← codim_chart g w p] at hq
  have e : higher R Z = I.inclusionMap.val.base '' H := by
    ext x
    exact ⟨fun hx => ⟨⟨x,(support_vanishing w.1).ge hx.1⟩,hx.2,rfl⟩,by
      rintro ⟨p,hp,rfl⟩
      exact ⟨(support_vanishing w.1).le p.property,hp⟩⟩
  rw [e]
  exact I.presentation.closed.isClosedMap _ hw

theorem higher_open (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (Z : Set R.space) : higher S (i.val.base ⁻¹' Z) = i.val.base ⁻¹' higher R Z := by
  ext y
  change _ ∧ Codimension.atPoint S _ y ≠ 1 ↔ _ ∧ Codimension.atPoint R Z (i.val.base y) ≠ 1
  rw [codim_open i]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
