module

public import ANNS.ChapterIII.SurfaceParametersDerivative

/-! # ANNS III.2.71–72. Simultaneous coordinates for any two generators of the maximal ideal -/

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
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}

def readPair (c : Center M p 1) (a b : LocalRing M.object p) : H 2 → H 2 :=
  fun z i => readFun c (![a,b] i) z

variable (c : Center M p 1) (hg : maximalIdeal (LocalRing M.object p) = Ideal.span {a,b})

include hg in
theorem invertible_pair : Function.Bijective (fderiv ℂ (readPair c a b) 0) := by
  have hd : ∀ i : Fin 2, DifferentiableAt ℂ (readFun c (![a,b] i)) 0 :=
    fun i => (read_analytic c _).differentiableAt
  let L := fderiv ℂ (readPair c a b) 0
  have hi : Function.Injective L := by
    intro u v h
    have he : L (u-v) = 0 := by rw [map_sub,h,sub_self]
    rw [show L = _ from fderiv_pi hd] at he
    exact sub_eq_zero.mp (joint_kernel c hg (congrFun he 0) (congrFun he 1))
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi⟩

include hg in
theorem pair_zero : readPair c a b 0 = 0 := by
  funext i
  fin_cases i
  · exact read_zero c (hg.ge (Ideal.subset_span (by simp)))
  · exact read_zero c (hg.ge (Ideal.subset_span (by simp)))

include hg in
theorem inverse_coordinates :
    ∃ d : Center M p 1, ∀ z : X, d.e z = readPair c a b (c.e z) := by
  have ha : AnalyticAt ℂ (readPair c a b) 0 :=
    AnalyticAt.pi (f := fun i : Fin 2 => readFun c (![a,b] i)) (fun _ => read_analytic c _)
  obtain ⟨g,U,V,hu,_,_,_,e⟩ := local_inverse ha (invertible_pair c hg)
    (univ_mem (α := H 2)) (univ_mem (α := H 2))
  let d : Center M p 1 := ⟨c.e.trans e.homeo,c.admitted.post e.forward e.backward,
    ⟨c.mem,show c.e p ∈ U by rwa [c.zero]⟩,
    show readPair c a b (c.e p) = 0 by rw [c.zero,pair_zero c hg]⟩
  exact ⟨d,fun _ => rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
