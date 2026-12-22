module

public import ANNS.ChapterIII.PlaneCurveLines
public import ANNS.ChapterIII.FatPointIdeal

/-! # ANNS Exercise III.3. Two coordinate lines meet once and transversely -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open IsLocalRing Intersection

theorem line_meet (i : Ind) :
    line (i.succAbove 0) ∩ line (i.succAbove 1) = {axis i} := by
  ext x
  constructor
  · intro hx
    have h (k : Fin 2) : x ∈ line (i.succAbove k) := by fin_cases k; exact hx.1; exact hx.2
    obtain ⟨j,hj⟩ := Equation.cover x
    have hij : j = i := by
      by_contra e
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
      exact (line_iff _).mp (h k) hj
    subst j
    let z := ratios (pivot i) x
    have e : (panel i).incl.val.base z = x := point_ratios _ hj
    have hz : z = 0 := by
      funext k
      change z ∈ Node.axis k
      rw [← preimage_line i k,mem_preimage,e]
      exact h k
    rw [← e,hz]
    rfl
  rintro rfl
  have h (k : Fin 2) : axis i ∈ line (i.succAbove k) := by
    change (0:H 2) ∈ (panel i).incl.val.base ⁻¹' line (i.succAbove k)
    rw [preimage_line]
    rfl
  exact ⟨h _,h _⟩

theorem conormal_axes :
    maximalIdeal (LocalRing Node.A.object (0:H 2)) =
      (vanishing Node.A.object (Node.axis 0)).atPoint (0:H 2) ⊔
      (vanishing Node.A.object (Node.axis 1)).atPoint (0:H 2) := by
  have e := Surface.FatPoint.germ_J
  rw [Surface.FatPoint.J,Resolution.pair_stalk,Ideal.span_insert] at e
  rw [atlas_vanishing,atlas_vanishing]
  change _ = (Node.B 0).atPoint (0:H 2) ⊔ (Node.B 1).atPoint (0:H 2)
  rw [Node.axis_ideal,Node.axis_ideal]
  exact e.symm

theorem spanning (i : Ind) :
    maximalIdeal (LocalRing R (axis i)) ≤
      (vanishing R (line (i.succAbove 0))).atPoint (axis i) ⊔
      (vanishing R (line (i.succAbove 1))).atPoint (axis i) := by
  let a := (panel i).incl
  let e := openStalk a (0:H 2)
  let I := (vanishing R (line (i.succAbove 0))).atPoint (a.val.base (0:H 2)) ⊔
      (vanishing R (line (i.succAbove 1))).atPoint (a.val.base (0:H 2))
  change maximalIdeal (LocalRing R (a.val.base (0:H 2))) ≤ I
  rw [← I.comap_map_of_bijective e.toRingHom e.bijective,← Ideal.map_le_iff_le_comap,
    map_maximalIdeal_of_surjective e.toRingHom e.surjective]
  change _ ≤ Ideal.map (LocalCoordinates.localMap a (0:H 2)) I
  rw [show I = _ ⊔ _ from rfl,Ideal.map_sup,map_open,map_open]
  unfold a
  rw [preimage_line,preimage_line]
  exact conormal_axes.le

theorem transverse (i : Ind) : Transverse R (line (i.succAbove 0)) (line (i.succAbove 1)) := by
  intro x h
  have e : x = axis i := (line_meet i).le h
  subst x
  exact ⟨smooth_line _ h.1,smooth_line _ h.2,(spanning i).trans le_sup_left⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
