module

public import ANNS.ChapterIII.PrincipalPointOrder
public import ANNS.ChapterIII.RadialCriterion

/-! # ANNS III.2.71–72. A sharp radial-order test in every exceptional direction -/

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

/-- The initial forms of order m have no common zero in projective space. -/
def FullInitial (J : DefiningIdeal M.object) (m : ℕ) : Prop :=
  J.atPoint p ≤ maximalIdeal (LocalRing M.object p) ^ m ∧
    ∀ v : H (n+1), v ≠ 0 → ∃ z ∈ J.atPoint p, radial ((chartProbe c).probe z) v = m

variable [T1Space X]

theorem ray_through (y : c.space) (hy : y ∈ c.divisor) :
    ∃ w : Model n, Tautological.beta (basis n) w ≠ 0 ∧ arc c w 0 = y := by
  obtain ⟨ℓ,rfl⟩ := c.over_center.le hy
  induction ℓ using Projectivization.ind with
  | h v hv =>
    let w : Model n := Tautological.insert (basis n)
      (Projectivization.mk ℂ v hv) v (Tautological.mem_line v hv)
    refine ⟨w,hv,?_⟩
    have h : fiberRay w 0 =
        Tautological.zeroSection (basis n) (Projectivization.mk ℂ v hv) := by
      apply Tautological.ext
      · rfl
      · exact zero_smul ℂ v
    rw [arc,Function.comp_apply,h]
    exact c.ofLocal_zero _

theorem arc_detects (h : FullInitial c J m) (w : Model n)
    (hv : Tautological.beta (basis n) w ≠ 0) :
    ¬(extendIdeal c.morphism J).atPoint (arc c w 0) ≤
      maximalIdeal (LocalRing c.atlas.object (arc c w 0)) ^ (m+1) := by
  intro he
  obtain ⟨z,hz,ha⟩ := h.2 _ hv
  obtain ⟨U,hp,s,rfl⟩ := M.object.space.presheaf.exists_germ_eq z
  have e : c.morphism.val.base (arc c w 0) = p := arc_zero c w
  have hb := lifted_order (u := c.morphism) (a := chartProbe c) (b := probeArc c w)
    (v := Tautological.beta (basis n) w) e (down_arc c w) hp (show M.Ring U from s)
  change radial ((chartProbe c).probe (germAt M.object hp s)) _ = m at ha
  rw [hb] at ha
  apply lt_irrefl (m : ℕ∞)
  refine next_iff.mp (le_trans ((probeArc c w).arc_order
    (Z := {(arc c w 0)}) (mem_singleton _) ?_) ha.le)
  rw [point_stalk]
  apply he
  rw [extended_stalk]
  apply Ideal.mem_map_of_mem
  have hm (q : X) (hq : q ∈ U) (eq : q = p) : germAt M.object hq s ∈ J.atPoint q := by
    subst q
    exact hz
  exact hm _ _ e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
