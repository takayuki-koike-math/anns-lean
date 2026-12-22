module

public import ANNS.ChapterIII.IntersectionReducedCycle

/-! # ANNS III.2.144. Recovering the count for one prime with the same normalization of degree -/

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

variable (h : IsComplexManifold R) (b : PureDim R 2) (r : Resolver R)

variable (P Q : Component R) (hc : IsCompact P.val)

include h b hc in
theorem asCurve : Curve R P.val :=
  ⟨P.property.1,hc,dim_prime h b P⟩

def mainComponent : Components.components R P.val :=
  ⟨P.val,⟨P.property.1,P.property.2.1,Subset.rfl⟩,fun _ ht _ => ht.2.2⟩

theorem onlyComponent (U : Components.components R P.val) : U.val = P.val :=
  Subset.antisymm U.property.1.2.2
    (U.property.2 (mainComponent P).property.1 U.property.1.2.2)

theorem curveCycle_unit :
    curveCycle (asCurve h b P hc) h b = unitCycle P hc := by
  let c := asCurve h b P hc
  have e (U : Components.components R P.val) : primeOf c h b U = P :=
    Subtype.ext (onlyComponent P U)
  apply Subtype.ext
  apply Weil.ext
  intro Q
  change (curveCycle c h b).val.val Q = (single P).val Q
  rw [single_apply]
  by_cases he : Q = P
  · rw [ite_eq_left he,he]
    have hh := cycle_one c h b (mainComponent P)
    rwa [e] at hh
  rw [ite_eq_right he]
  exact not_ne_iff.mp fun hn => by
    obtain ⟨U,hu⟩ := (cycle_mem c h b Q).mp hn
    exact he (hu.trans (e U))

theorem Transverse.symm {W : Set R.space} (t : Transverse R Z W) : Transverse R W Z := by
  intro x hx
  obtain ⟨ha,hb,hs⟩ := t x ⟨hx.2,hx.1⟩
  exact ⟨hb,ha,by rw [sup_comm ((vanishing R W).atPoint x)]; exact hs⟩

theorem single_reduced : Reduced (single P) := by
  intro Q hn
  rw [single_apply] at hn ⊢
  exact ite_eq_left (by_contra fun he => hn (ite_eq_right he))

theorem prime_transverse (t : Transverse R P.val Q.val) :
    pair h b r (unitCycle P hc) (single Q) = ((P.val ∩ Q.val).ncard : ℤ) := by
  rw [← curveCycle_unit h b P hc,pair_curve]
  have ht : Transverse R P.val (Weil.support (single Q)) := by rwa [single_support]
  have he := (proposition_2_143 (asCurve h b P hc) h b
    (chooseSources (asCurve h b P hc) h b r) ht (single_reduced Q)).2
  rwa [single_support] at he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection