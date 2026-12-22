module

public import ANNS.ChapterIII.SamuelComponentPieces
public import ANNS.ChapterIII.OkaProperImages

/-! # ANNS III.2.71–72. A first smooth center covering a dense part of the singular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

/-- A proper analytic part of the singular locus. -/
structure Thin (R : LocRingSpC) (A : Set R.space) : Prop where
  analytic : AnalyticSubset R A
  inside : A ⊆ singular R
  misses : ¬ singular R ⊆ A

theorem Thin.start (h : (singular R).Nonempty) : Thin R ∅ :=
  ⟨empty_analytic _,empty_subset _,fun c => (c h.choose_spec).elim⟩

theorem Thin.dense (a : Thin R A) (h : IsComplexSpace R) (hr : Reduced R) :
    Dense Aᶜ :=
  (dense_outside h hr).mono (compl_subset_compl.mpr a.inside)

/-- Any successful finite prefix over a compact set must reach every singular
point of that set. Only the part of the tail above that set is used. -/
theorem touched (h : IsComplexManifold S) (e : Over π A) (v : Over ρ W)
    (l : W ⊆ π.val.base ⁻¹' (singular R \ K)) : K ∩ singular R ⊆ A := by
  intro x hx
  by_contra hn
  obtain ⟨y,rfl⟩ := e.onto x
  obtain ⟨z,rfl⟩ := v.onto y
  have hy : ρ.val.base z ∈ singular T :=
    (Monomial.LocalCrossing.singular_off e hn).mpr hx.2
  have hz : ρ.val.base z ∉ W := fun a => (l a).2 hx.1
  exact ((Monomial.LocalCrossing.singular_off v hz).mpr hy) (h.chart z)

theorem union_image (v : Over π A) (w : AnalyticSubset T W) :
    AnalyticSubset R (A ∪ π.val.base '' W) :=
  Branches.analytic_union v.analytic (analytic_proper_image π v.source v.target w
    (v.proper.comp (analytic_closed w).isProperMap_subtypeVal))

/-- A compact set meeting the complement of each proper analytic part. -/
structure Detects (R : LocRingSpC) (K : Set R.space) : Prop where
  compact : IsCompact K
  meets : (singular R).Nonempty
  determines : ∀ {A}, Thin R A → ¬ K ∩ singular R ⊆ A

/-- After finitely many blow-ups supported over A, a single smooth center
covers all of the remaining singular locus. -/
def Reached (R : LocRingSpC) : Prop :=
  ∃ (A : Set R.space) (_ : Thin R A) (T : LocRingSpC) (π : T ⟶ R) (k : ℕ)
    (_ : Steps π A k) (W : Set T.space), Smooth T W ∧
    W ⊆ π.val.base ⁻¹' singular R ∧ singular R ⊆ A ∪ π.val.base '' W

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
