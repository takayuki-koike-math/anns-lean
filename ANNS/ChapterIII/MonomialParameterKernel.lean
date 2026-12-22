module

public import ANNS.ChapterIII.MarkedAdaptedSurface

/-! # ANNS III.2.71–72. Detecting tangent vectors by any finite set of local parameters. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}
open SurfaceDescent SurfaceDescent.Curve
variable {t : Fin (n+1) → LocalRing M.object p}

theorem derivative_span {O : Type} [CommRing O] [IsLocalRing O]
    {α : ℂ →+* O} {s : Fin k → O} (D : FieldDer α)
    (hg : maximalIdeal O = Ideal.span (range s)) (hs : ∀ i, D (s i) ∈ maximalIdeal O)
    (x : O) (hx : x ∈ maximalIdeal O) : D x ∈ maximalIdeal O := by
  rw [hg] at hx
  induction hx using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,rfl⟩ := hb
    exact hs i
  | zero =>
    have e : D 0 = 0 := by simp
    rw [e]
    exact Ideal.zero_mem _
  | add u v _ _ hu hv =>
    rw [D.add]
    exact Ideal.add_mem _ hu hv
  | smul r b hb h =>
    change D (r*b) ∈ _
    rw [D.mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r h) (Ideal.mul_mem_right _ _ (hg.ge hb))

variable (c : Center M p n)

def readGerm (c : Center M p n) (a : LocalRing M.object p) : H (n+1) → ℂ :=
  (chartEquiv c a).representative

theorem readGerm_analytic (a : LocalRing M.object p) : AnalyticAt ℂ (readGerm c a) 0 :=
  (chartEquiv c a).representative_analytic

theorem readGerm_zero (ha : a ∈ maximalIdeal (LocalRing M.object p)) : readGerm c a 0 = 0 := by
  have hv : readGerm c a 0 = Oka.HolGerm.value (chartEquiv c a) :=
    congrArg Germ.value (chartEquiv c a).representative_germ
  rw [hv]
  by_contra he
  have hu := (Oka.HolGerm.isUnit_of_value_ne_zero _ he).map (chartEquiv c).symm
  rw [RingEquiv.symm_apply_apply] at hu
  exact (show ¬ IsUnit a from ha) hu

theorem line_maximal {v : H (n+1)} (ha : fderiv ℂ (readGerm c a) 0 v = 0) :
    line c v a ∈ maximalIdeal (LocalRing M.object p) := by
  change ¬ IsUnit _
  intro he
  have hu := he.map (chartEquiv c)
  rw [line,FieldDer.pull_apply] at hu
  exact (Oka.HolGerm.isUnit_iff_value_ne_zero _).mp hu ha


theorem kernel_zero (hg : maximalIdeal (LocalRing M.object p) = Ideal.span (range t))
    {v : H (n+1)} (h : ∀ i, fderiv ℂ (readGerm c (t i)) 0 v = 0) : v = 0 := by
  funext i
  have hi : coordinate c i ∈ maximalIdeal (LocalRing M.object p) :=
    (coordinate_span c).ge (Ideal.subset_span (mem_range_self _))
  have he := derivative_span (line c v) hg
    (fun j => line_maximal c (h j)) _ hi
  rw [line_coordinate] at he
  change v i = 0
  by_contra hn
  exact (show ¬ IsUnit _ from he) ((isUnit_iff_ne_zero.mpr hn).map _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters
