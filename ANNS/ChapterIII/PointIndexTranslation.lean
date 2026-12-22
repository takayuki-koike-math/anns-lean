module

public import ANNS.ChapterIII.CompactDivisorClass

/-! # ANNS III.2, (197). Twisting by arbitrary signed divisors from the one-point increment -/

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
variable [CompactSpace R.space] (h : IsComplexManifold R)
    (f : Picard.Classes R → ℤ)

/-- The subgroup of translations on which f has the expected increment. -/
def shifts : AddSubgroup (Weil.Divisor R) where
  carrier := {D | ∀ M,f (M + lineOf h D) = f M + mass R D}
  zero_mem' M := by rw [map_zero,add_zero,map_zero,add_zero]
  add_mem' := by
    intro D E a b M
    change f (M + lineOf h (D+E)) = f M + mass R (D+E)
    rw [map_add,← add_assoc,b,a,map_add,add_assoc]
  neg_mem' := by
    intro D a M
    change f (M + lineOf h (-D)) = f M + mass R (-D)
    have he : f (M + -lineOf h D + lineOf h D) = f (M + -lineOf h D) + mass R D := a _
    rw [add_assoc,neg_add_cancel,add_zero] at he
    rw [map_neg,map_neg,he,add_neg_cancel_right]

def Increments : Prop :=
  ∀ (M : Picard.Classes R) (P : Component R), f (M + lineOf h (single P)) = f M + 1

variable {h f}

theorem increment_all (hf : Increments h f) (M : Picard.Classes R) (D : Weil.Divisor R) :
    f (M + lineOf h D) = f M + mass R D := by
  have hd : D ∈ shifts h f := by
    rw [decomposition D (support_closed D).isCompact]
    apply AddSubgroup.sum_mem
    intro P _
    apply AddSubgroup.zsmul_mem
    intro K
    rw [hf,mass_single]
  exact hd M

theorem difference (hf : Increments h f) (D : Weil.Divisor R) :
    f (lineOf h D) - f 0 = mass R D := by
  have he := increment_all hf 0 D
  rw [zero_add] at he
  rw [he,add_sub_cancel_left]

theorem represented (hf : Increments h f) (P : Component R)
    (hp : ∀ M,0 < f M → M ∈ (lineOf h).range) :
    Surjective (lineOf h) := by
  intro M
  let D := (1-f M) • single P
  have hm : 0 < f (M + lineOf h D) := by
    unfold D
    rw [increment_all hf,map_zsmul,mass_single,zsmul_eq_mul,Int.cast_id,mul_one]
    omega
  obtain ⟨E,he⟩ := hp _ hm
  exact ⟨E-D,by rw [map_sub,he,add_sub_cancel_right]⟩

def normalized (hf : Increments h f) (hs : Surjective (lineOf h)) : Picard.Classes R →+ ℤ where
  toFun M := f M - f 0
  map_zero' := sub_self _
  map_add' M N := by
    obtain ⟨D,rfl⟩ := hs N
    rw [increment_all hf,difference hf]
    omega

theorem normalized_value (hf : Increments h f) (hs : Surjective (lineOf h)) (D : Weil.Divisor R) :
    normalized hf hs (lineOf h D) = mass R D :=
  difference hf D

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex