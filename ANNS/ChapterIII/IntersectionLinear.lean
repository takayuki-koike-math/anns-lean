module

public import ANNS.ChapterIII.IntersectionCycle

/-! # ANNS III.2.144. Summation of arbitrary additive invariants with signed multiplicities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Weil Principal Modification

variable {A : Type*} [AddCommGroup A] (f : Component R → A)

def Cycle.evaluate (D : Cycle R) : A :=
  ∑ P ∈ active D.val D.compact,D.val.val P • f P

theorem Cycle.evaluate_on (D : Cycle R) (s : Finset (Component R))
    (hs : ∀ P, D.val.val P ≠ 0 → P ∈ s) :
    D.evaluate f = ∑ P ∈ s,D.val.val P • f P := by
  apply Finset.sum_subset
  · exact fun P hp => hs P ((mem_active _ _ P).mp hp)
  intro P _ hp
  have he : D.val.val P = 0 := not_ne_iff.mp fun hn => hp ((mem_active _ _ _).mpr hn)
  rw [he,zero_smul]

def linearExtension : Cycle R →+ A where
  toFun := Cycle.evaluate f
  map_zero' := by
    apply Finset.sum_eq_zero
    exact fun P _ => zero_smul ℤ (f P)
  map_add' D E := by
    let s := active D.val D.compact ∪ active E.val E.compact
    have d : ∀ P,D.val.val P ≠ 0 → P ∈ s :=
      fun P hP => Finset.mem_union_left _ ((mem_active _ _ _).mpr hP)
    have e : ∀ P,E.val.val P ≠ 0 → P ∈ s :=
      fun P hP => Finset.mem_union_right _ ((mem_active _ _ _).mpr hP)
    have de : ∀ P,(D+E).val.val P ≠ 0 → P ∈ s := by
      intro P hp
      by_cases hd : D.val.val P = 0
      · exact e P fun he => hp (show D.val.val P + E.val.val P = 0 by rw [hd,he,zero_add])
      exact d P hd
    rw [Cycle.evaluate_on _ _ s de,Cycle.evaluate_on _ _ s d,
      Cycle.evaluate_on _ _ s e,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => add_smul (D.val.val P) (E.val.val P) _

theorem linearExtension_prime (P : Component R) (hc : IsCompact P.val) :
    linearExtension f (unitCycle P hc) = f P := by
  change Cycle.evaluate f (unitCycle P hc) = _
  rw [Cycle.evaluate_on _ _ {P} (fun Q hq => by
    by_contra hn
    exact hq (ite_eq_right (mt Finset.mem_singleton.mpr hn))),Finset.sum_singleton]
  change (single P).val P • f P = _
  rw [single_apply,ite_eq_left rfl,one_smul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection