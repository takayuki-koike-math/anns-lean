module

public import ANNS.ChapterIII.WeakQComplete

/-! # ANNS III.2.150–151. The same exhaustion and its exceptional compact set on the reduction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}

theorem exhaustion_homeo (j : Y ≃ₜ X) : Exhausts (u ∘ j) ↔ Exhausts u := by
  refine forall_congr' fun c => ?_
  rw [← j.isCompact_preimage,j.preimage_closure]
  rfl

open Reduction

theorem complete_reduction (a : IsComplexSpace R) :
    QComplete a s q ↔ QComplete (Reduction.complex a) s q := by
  constructor
  · rintro ⟨v,d,b,p⟩
    exact ⟨v ∘ topology R,(reduction_global a).mp d,
      (exhaustion_homeo (topology R)).mpr b,(reduction_global a).mp p⟩
  rintro ⟨v,d,b,p⟩
  let u := v ∘ (topology R).symm
  have h : u ∘ topology R = v :=
    funext fun x => congrArg v ((topology R).symm_apply_apply x)
  refine ⟨u,(reduction_global a).mpr ?_,(exhaustion_homeo (topology R).symm).mpr b,
    (reduction_global a).mpr ?_⟩ <;> rwa [h]

theorem convex_reduction (a : IsComplexSpace R) :
    QConvex a s q ↔ QConvex (Reduction.complex a) s q := by
  constructor
  · rintro ⟨v,d,b,K,t,p⟩
    exact ⟨v ∘ topology R,(reduction_global a).mp d,
      (exhaustion_homeo (topology R)).mpr b,(topology R) ⁻¹' K,
      (topology R).isCompact_preimage.mpr t,(reduction_on a).mp p⟩
  rintro ⟨v,d,b,L,t,p⟩
  let u := v ∘ (topology R).symm
  have h : u ∘ topology R = v :=
    funext fun x => congrArg v ((topology R).symm_apply_apply x)
  refine ⟨u,(reduction_global a).mpr ?_,(exhaustion_homeo (topology R).symm).mpr b,
    (topology R).symm ⁻¹' L,(topology R).symm.isCompact_preimage.mpr t,(reduction_on a).mpr ?_⟩
  · rwa [h]
  rw [h]
  intro y hy
  apply p
  change (topology R).symm (topology R y) ∉ L at hy
  rwa [(topology R).symm_apply_apply] at hy

end ANNS.ChapterIII.QConvexity
