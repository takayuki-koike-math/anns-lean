module

public import ANNS.ChapterIII.MarkedHypersurfaceShrink
public import ANNS.ChapterIII.MarkedStageTransport

/-! # ANNS III.2.71–72. Compare a chosen blowup of an open chart with the ambient stage. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {W₁ W₂ V₂ : Set S.space} {f : M.ideal.object ⟶ S} {u : T ⟶ S}
    {U₂ : Set T.space} {s₁ : S ⟶ R}

theorem FiniteIdeal.stage_chart [LocallyRingedSpace.IsOpenImmersion i.val]
    (b : Stage π Z) (t : Stage q (i.val.base ⁻¹' Z))
    (e : P = A.pull i) (a : AlongCenter A.ideal Z n)
    (v : AlongCenter P.ideal (i.val.base ⁻¹' Z) n) :
    ∃ j : L ⟶ T, LocallyRingedSpace.IsOpenImmersion j.val ∧ j ≫ π = q ≫ i ∧
      P.up t v = (A.up b a).pull j := by
  have hq : BlowsUp (extendIdeal i (vanishing R Z)) q := by
    rw [IdentityGluing.vanishing_pull]
    exact RegularCenter.universal t
  obtain ⟨s⟩ := RegularCenter.comparison (RegularCenter.universal b) i hq
  exact ⟨s.lift,s.immersion,s.comm,FiniteIdeal.up_square s b t e rfl a v⟩

theorem slice_center_preimage (Y : Set S.space)
    (h : M.ideal.inclusionMap.val.base ⁻¹' Z ⊆ f.val.base ⁻¹' W) :
    M.ideal.inclusionMap.val.base ⁻¹' (Z ∪ M.ideal.inclusionMap.val.base '' (f.val.base ⁻¹' Y)) ⊆
      f.val.base ⁻¹' (W ∪ Y) := by
  rw [preimage_union,preimage_union,inside_preimage]
  exact union_subset_union h Subset.rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
