module

public import ANNS.ChapterIII.PrincipalPointTransform

/-! # ANNS III.2.71–72. Powers of the maximal ideal and coordinate powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {n m k : ℕ} {I : DefiningIdeal R} {J : DefiningIdeal M.object}
variable (c : Center M p n)

open Oka (HolGerm)
open Oka.HolGerm (ofFun)

def coordinate (j : Fin (n+1)) : LocalRing M.object p :=
  (chartEquiv c).symm (ofFun (fun w : H (n+1) => w j)
    ((ContinuousLinearMap.proj j : H (n+1) →L[ℂ] ℂ).analyticAt _))

theorem coordinate_value (j : Fin (n+1)) :
    (chartProbe c).probe (coordinate c j) = ofFun (fun w : H (n+1) => w j)
      ((ContinuousLinearMap.proj j : H (n+1) →L[ℂ] ℂ).analyticAt _) :=
  (chartEquiv c).apply_symm_apply _

theorem coordinate_mem (j : Fin (n+1)) :
    coordinate c j ∈ maximalIdeal (LocalRing M.object p) := by
  apply (M.object.germValue_eq_zero p _).mp
  rw [← (chartProbe c).probe_value,coordinate_value,Oka.HolGerm.value_ofFun]
  rfl

theorem radial_coordinate (m : ℕ) {v : H (n+1)} {j : Fin (n+1)} (hv : v j ≠ 0) :
    radial ((chartProbe c).probe (coordinate c j ^ m)) v = m := by
  rw [map_pow,coordinate_value]
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    have hu : (1 : HolGerm (H (n+1))) = ofFun (fun _ : H (n+1) => (1 : ℂ))
        analyticAt_const := Subtype.ext rfl
    rw [hu]
    simpa only [Nat.cast_zero] using radial_homogeneous (k := 0) (f := fun _ : H (n+1) => (1 : ℂ))
      analyticAt_const (by simp) (v := v) one_ne_zero
  | succ m ih =>
    have h := radial_homogeneous (k := 1) (f := fun w : H (n+1) => w j)
      ((ContinuousLinearMap.proj j : H (n+1) →L[ℂ] ℂ).analyticAt _)
      (by intro t w; rw [pow_one]; rfl) (v := v) hv
    rw [pow_succ,radial_mul,ih,h,Nat.cast_add,Nat.cast_one]

theorem full_of_powers (ha : J.atPoint p ≤ maximalIdeal (LocalRing M.object p) ^ m)
    (hb : ∀ j, coordinate c j ^ m ∈ J.atPoint p) : FullInitial c J m := by
  refine ⟨ha,?_⟩
  intro v hv
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 :=
    not_forall.mp (fun e => hv (funext e))
  exact ⟨_,hb j,radial_coordinate c m hj⟩

theorem full_maximal (ha : J.atPoint p = maximalIdeal (LocalRing M.object p) ^ m) :
    FullInitial c J m := by
  apply full_of_powers c ha.le
  intro j
  rw [ha]
  exact Ideal.pow_mem_pow (coordinate_mem c j) m

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
