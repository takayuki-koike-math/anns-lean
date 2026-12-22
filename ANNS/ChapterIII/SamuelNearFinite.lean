module

public import ANNS.ChapterIII.SamuelNearRefine

/-! # ANNS III.2.71–72. Finite log resolutions and the associated divisor on relatively compact opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 903000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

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

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

theorem HasLog.formula (a : HasLog R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (b : LogResolution (singularIdeal R) π),
      ∃! E : Cartier.Divisor T,
        (∃ he : Effective E, extendIdeal π (singularIdeal R) = Twist.ideal he) ∧
        HasSNC (toWeil b.smooth E) := by
  obtain ⟨T,π,b⟩ := a
  exact ⟨T,π,b,b.formula_168⟩

theorem finite_near (h : IsComplexSpace R) (hr : Reduced R) (k : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ HasLog (R.restrict U) ∧ FiniteResolution (R.restrict U) := by
  obtain ⟨U,c,a⟩ := (log_near h hr k).ordinary
  exact ⟨U,c,a,a.finite (space_out (inclusion R U) h)
    (ReducedFunctions.reduced_open (inclusion R U) hr)⟩

theorem log_window (h : IsComplexSpace R) (hr : Reduced R)
    (U : Opens R.space) (w : IsCompact (closure (U : Set R.space))) :
    HasLog (R.restrict U) :=
  (log_near h hr w).pull (inclusion R U)
    ((OpenLift.incl_range R U).le.trans subset_closure)

theorem finite_window (h : IsComplexSpace R) (hr : Reduced R)
    (U : Opens R.space) (w : IsCompact (closure (U : Set R.space))) :
    FiniteResolution (R.restrict U) :=
  (log_window h hr U w).finite (space_out (inclusion R U) h)
    (ReducedFunctions.reduced_open (inclusion R U) hr)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
