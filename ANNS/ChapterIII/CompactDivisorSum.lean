module

public import ANNS.ChapterIII.DivisorSupport
public import ANNS.ChapterIII.SinglePrimeDivisor

/-! # ANNS III.2, (197). Finite expansion of any compactly supported Weil divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Weil Principal
variable (D : Weil.Divisor R)

theorem finite_coefficients (hD : IsCompact (support D)) :
    (Function.support D.val).Finite := by
  apply (on_compact D hD).subset
  intro P hp
  obtain ⟨x,hx⟩ := Component.nonempty P
  exact ⟨hp,x,hx,P,hp,hx⟩

def active (hD : IsCompact (support D)) : Finset (Component R) :=
  (finite_coefficients D hD).toFinset

variable (hD : IsCompact (support D))

theorem mem_active (P : Component R) :
    P ∈ active D hD ↔ D.val P ≠ 0 :=
  Set.Finite.mem_toFinset _

def orderAt (P : Component R) : Weil.Divisor R →+ ℤ where
  toFun M := M.val P
  map_zero' := rfl
  map_add' _ _ := rfl

theorem expand (s : Finset (Component R)) (hs : ∀ P, D.val P ≠ 0 → P ∈ s) :
    D = ∑ P ∈ s, D.val P • single P := by
  refine Weil.ext fun Q => ?_
  change D.val Q = orderAt Q _
  rw [map_sum,Finset.sum_eq_single Q]
  · rw [map_zsmul]
    change D.val Q = D.val Q • (single Q).val Q
    rw [single_apply,ite_eq_left rfl,zsmul_eq_mul,Int.cast_id,mul_one]
  · intro P _ hp
    rw [map_zsmul]
    change D.val P • (single P).val Q = 0
    rw [single_apply,ite_eq_right (Ne.symm hp),smul_zero]
  · intro hq
    rw [show D.val Q = 0 from not_ne_iff.mp (fun hn => hq (hs Q hn)),zero_smul,map_zero]

theorem decomposition :
    D = ∑ P ∈ active D hD, D.val P • single P :=
  expand D _ (fun P => (mem_active D hD P).mpr)

def totalOrder (hD : IsCompact (support D)) : ℤ := ∑ P ∈ active D hD, D.val P

theorem total_on (s : Finset (Component R)) (hs : ∀ P, D.val P ≠ 0 → P ∈ s) :
    totalOrder D hD = ∑ P ∈ s,D.val P := by
  apply Finset.sum_subset
  · exact fun P hp => hs P ((mem_active D hD P).mp hp)
  · exact fun P _ hp => not_ne_iff.mp fun hn => hp ((mem_active D hD P).mpr hn)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex