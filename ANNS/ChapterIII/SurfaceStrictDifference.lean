module

public import ANNS.ChapterIII.SurfaceStrictClosure

/-! # ANNS III.2.71–72. Removing an exceptional prime by saturation and topological closure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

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
open Branches
variable {s w : LocalRing R x} {Q P : SetGerm R x}

theorem cancel_prime {D : Type} [CommRing D] [IsDomain D] {p a b : D}
    (hp : Prime p) (ha : ¬ p ∣ a) (he : p*b ∈ Ideal.span {a}) : b ∈ Ideal.span {a} := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp he
  obtain ⟨v,rfl⟩ := (hp.dvd_or_dvd (show p ∣ a*c from ⟨b,hc.symm⟩)).resolve_left ha
  exact Ideal.mem_span_singleton.mpr ⟨v,mul_left_cancel₀ hp.ne_zero
    (by rw [hc,mul_left_comm])⟩

theorem difference_ideal [IsDomain (LocalRing R x)] (h : IsComplexSpace R)
    (hw : AnalyticSubset R W) (he : AnalyticSubset R E)
    (hs : (vanishing R E).atPoint x = Ideal.span {s})
    (hp : Prime s) (hn : ¬ s ∣ w) (hr : (Ideal.span {w}).IsRadical)
    (ht : (vanishing R W).atPoint x = Ideal.span {s} ⊓ Ideal.span {w}) :
    (vanishing R (closure (W \ E))).atPoint x = Ideal.span {w} := by
  apply le_antisymm
  · intro b hb
    apply cancel_prime hp hn
    have hi := ideal_sdiff (x := x) h W E
    rw [hs,ht] at hi
    exact (show s * b ∈ Ideal.span {s} ⊓ Ideal.span {w} from hi
      ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),Ideal.mul_mem_left _ _ hb⟩).2
  have hz := zero_analytic h (Ideal.span {w})
  have hc : setGerm R x W = setGerm R x E ⊔ zeroGerm h (Ideal.span {w}) := by
    apply eq_of_ideals h (analytic_germ hw _) ((analytic_germ he _).sup hz)
    rw [ideal_sup h,germIdeal_eq,germIdeal_eq,theorem_2_37,hr.radical,hs,ht]
  exact (le_zero h _ _).mp (closure_sdiff_le hz hc.le)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
