module

public import ANNS.ChapterIII.MarkedHypersurfaceTransfer

/-! # ANNS III.2.71–72. Shrinking an ambient neighborhood along a nested open coefficient chart. -/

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

theorem slice_preimage {a : N.ideal.object ⟶ M.ideal.object} {j : N.ideal.object ⟶ L}
    (ha : a ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π)
    (hj : j ≫ q = a ≫ f)
    (h : M.ideal.inclusionMap.val.base ⁻¹' Z ⊆ f.val.base ⁻¹' W) :
    N.ideal.inclusionMap.val.base ⁻¹' (π.val.base ⁻¹' Z) ⊆
      j.val.base ⁻¹' (q.val.base ⁻¹' W) := by
  intro x hx
  change (N.ideal.inclusionMap ≫ π).val.base x ∈ Z at hx
  change (j ≫ q).val.base x ∈ W
  rw [← ha] at hx
  rw [hj]
  exact @h (a.val.base x) hx

theorem narrow_slice [LocallyRingedSpace.IsOpenImmersion f.val]
    (q : L ⟶ S) [LocallyRingedSpace.IsOpenImmersion q.val]
    (e : M.ideal.inclusionMap.val.base ⁻¹' K ⊆ f.val.base ⁻¹' range q.val.base) :
    ∃ (U : Opens R.space), K ⊆ U ∧
      ∃ (a : (M.pull (inclusion R U)).ideal.object ⟶ M.ideal.object)
        (j : (M.pull (inclusion R U)).ideal.object ⟶ L),
        LocallyRingedSpace.IsOpenImmersion j.val ∧
        a ≫ M.ideal.inclusionMap = (M.pull (inclusion R U)).ideal.inclusionMap ≫ inclusion R U ∧
        j ≫ q = a ≫ f := by
  let V : Opens M.ideal.object.space :=
    ⟨_,((embedding q).isOpen_range).preimage f.val.base.hom.continuous⟩
  obtain ⟨U,hU,hu⟩ := M.extend_window V e
  let i := inclusion R U
  obtain ⟨a,ha,ea⟩ := open_slice M.ideal i
  let _ := comp_open a f
  have h : range (a ≫ f).val.base ⊆ range q.val.base := by
    rintro _ ⟨x,rfl⟩
    apply @hu (a.val.base x)
    change (a ≫ M.ideal.inclusionMap).val.base x ∈ (U : Set R.space)
    rw [ea]
    exact (show U from (extendIdeal i M.ideal).inclusionMap.val.base x).property
  obtain ⟨j,hj,ej⟩ := sub_open (a ≫ f) q h
  exact ⟨U,hU,a,j,hj,ea,ej⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
