module

public import ANNS.ChapterIII.MonomialParameterKernel

/-! # ANNS III.2.71–72. Using prescribed generators as analytic coordinates in arbitrary positive dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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

def readTuple (c : Center M p n) (t : Fin (n+1) → LocalRing M.object p) : H (n+1) → H (n+1) :=
  fun z i => readGerm c (t i) z

variable (c : Center M p n) (hg : maximalIdeal (LocalRing M.object p) = Ideal.span (range t))

include hg in
theorem invertible : Function.Bijective (fderiv ℂ (readTuple c t) 0) := by
  have hd : ∀ i, DifferentiableAt ℂ (readGerm c (t i)) 0 :=
    fun i => (readGerm_analytic c _).differentiableAt
  let L := fderiv ℂ (readTuple c t) 0
  have hi : Function.Injective L := by
    intro u v h
    have he : L (u-v) = 0 := by rw [map_sub,h,sub_self]
    rw [show L = _ from fderiv_pi hd] at he
    exact sub_eq_zero.mp (kernel_zero c hg (fun i => congrFun he i))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi⟩

include hg in
theorem at_zero : readTuple c t 0 = 0 :=
  funext fun i => readGerm_zero c (hg.ge (Ideal.subset_span (mem_range_self i)))

include hg in
theorem inverse_tuple :
    ∃ d : Center M p n, ∀ z : X, d.e z = readTuple c t (c.e z) := by
  have ha : AnalyticAt ℂ (readTuple c t) 0 :=
    AnalyticAt.pi (f := fun i : Fin (n+1) => readGerm c (t i)) (fun _ => readGerm_analytic c _)
  obtain ⟨g,U,V,hu,_,_,_,e⟩ := local_inverse ha (invertible c hg)
    (univ_mem (α := H (n+1))) (univ_mem (α := H (n+1)))
  let d : Center M p n := ⟨c.e.trans e.homeo,c.admitted.post e.forward e.backward,
    ⟨c.mem,show c.e p ∈ U by rwa [c.zero]⟩,
    show readTuple c t (c.e p) = 0 by rw [c.zero,at_zero c hg]⟩
  exact ⟨d,fun _ => rfl⟩


theorem identify (c d : Center M p n) (i : Fin (n+1))
    (he : ∀ z, d.e z i = readGerm c a (c.e z)) : coordinate d i = a := by
  apply chart_injective c
  rw [SurfaceDescent.represent,TestMap.probe_germ (D := window d) _ d.mem (sectionCoord d i)]
  apply Subtype.ext
  change _ = (chartEquiv c a).val
  rw [← (chartEquiv c a).representative_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [(chartProbe c).near (D := window d) d.mem,
    c.e.open_target.eventually_mem c.target] with z hz ht
  exact ((chartProbe c).at_value (sectionCoord d i) hz).trans
    ((he (c.e.symm z)).trans (congrArg (readGerm c a) (c.e.right_inv ht)))


include c hg in
theorem choose_coordinates : ∃ d : Center M p n, ∀ i, coordinate d i = t i := by
  obtain ⟨d,e⟩ := inverse_tuple c hg
  exact ⟨d,fun i => identify c d i (fun z => congrFun (e z) i)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters
