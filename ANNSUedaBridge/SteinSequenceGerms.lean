module

public import ANNSUedaBridge.SteinSequencePoints
public import ANNSUedaBridge.SteinSequenceCharacteristic

/-! # ANNS IV.2.13. Idempotents in the actual inverse image of the analytic structure sheaf -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.SteinSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry AnalyticGeometry Atlas

abbrev incl : TopCat.of K ⟶ TopCat.of ℂ := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

/-- The inverse-image sheaf on K. Its stalks retain the full holomorphic germs. -/
abbrev sheaf := (TopCat.Sheaf.pullback CommRingCat.{0} incl).obj line.object.space.sheaf

abbrev sections := globalRing sheaf

def value (x : K) : sections →+* ℂ :=
  ((line.object.germValue x.val).comp
    (inverseImageStalk incl line.object.space.sheaf x).hom.hom).comp (read sheaf x)

/-- The characteristic section of the isolated point 1/(n+1). -/
def e (n : ℕ) : sections := (characteristic_exists sheaf (isolated n)).choose

theorem e_germ (n : ℕ) (x : K) :
    read sheaf x (e n) = if x = pt n then 1 else 0 := by
  simpa only [e,Set.mem_singleton_iff] using
    (characteristic_exists sheaf (isolated n)).choose_spec x

theorem value_e (n : ℕ) (x : K) : value x (e n) = if x = pt n then 1 else 0 := by
  unfold value
  rw [RingHom.comp_apply,e_germ]
  split
  · exact map_one _
  · exact map_zero _

theorem e_idempotent (n : ℕ) : e n ^ 2 = e n := by
  apply read_ext sheaf
  intro x
  rw [map_pow,e_germ]
  split <;> simp

theorem e_orthogonal {n m : ℕ} (h : n ≠ m) : e n * e m = 0 := by
  apply read_ext sheaf
  intro x
  rw [map_mul,e_germ,e_germ,map_zero]
  by_cases k : x = pt n
  · rw [ite_eq_right (show x ≠ pt m from fun w => h
      (pt_injective (k.symm.trans w))),mul_zero]
  rw [ite_eq_right k,zero_mul]

end
end ANNS.ChapterIV.SteinSequence
