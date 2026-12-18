module

public import ANNS.ChapterIII.AnalyticSetGerms

/-! # ANNS III.2.37. Rückert in Euclidean space including dimension zero and positive local exponents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

theorem euclidean (a : H n) (I : Ideal (LocalRing (Atlas.plain n).object a)) :
    let h := example_2_31_i (example_2_3_space n)
    germIdeal (Atlas.plain n).object a (zeroGerm h I) = I.radical :=
  theorem_2_37 (example_2_31_i (example_2_3_space n)) I

theorem exponent_near (hR : IsComplexSpace R) (J : DefiningIdeal R)
    (hJ : LocallyFinitelyGenerated J.asModule) (s : Sections R.space U) :
    (∀ y : U, y.val ∈ J.support → R.value y s = 0) ↔
    ∀ x ∈ U, ∃ (V : Opens R.space) (j : V ≤ U), x ∈ V ∧ ∃ n : ℕ, 0 < n ∧
      (R.space.presheaf.map (homOfLE j).op s) ^ n ∈ J.onOpen V := by
  rw [local_power hR J hJ]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  constructor
  · rintro ⟨V,j,hv,n,hn⟩
    exact ⟨V,j,hv,n+1,Nat.succ_pos _,by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn⟩
  rintro ⟨V,j,hv,n,_,hn⟩
  exact ⟨V,j,hv,n,hn⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
