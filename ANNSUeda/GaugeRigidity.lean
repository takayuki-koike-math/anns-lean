module

public import ANNSUeda.Gauge

/-! # ANNS IV.8.13. Local constancy on the center and finite shrinking. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

theorem System.eventually_transition [T2Space X] (A : System C J Ω) (j k : J)
    (x : X) (hx : x ∈ A.domain j ∩ A.domain k) :
    ∀ᶠ y in 𝓝 x,A.transition j k y = A.transition j k x :=
  locallyConstant_on_open_eventually_eq _ ((A.isOpen j).inter (A.isOpen k))
    (A.transition j k) (A.locally_constant j k) x hx

namespace Gauge
variable [T2Space X] (R : Main.CommonUnitRefinement A.toCover B.toCover L)
    (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1) (hb : B.Order 1)

include hs hc ha hb in
theorem locally :
    ∀ i, IsLocallyConstant (fun x : ↥(C ∩ R.domain i) => R.coefficient i x) := by
  apply Ueda.Normalization.compactReducedNormRigidity_proved C (hs.reduced hc.isClosed) hc
    L R.domain R.isOpen R.covers R.coefficient
  · exact fun i x hx =>
      ⟨R.domain i,R.isOpen i,hx.2,R.coefficient i,R.holomorphic i,fun _ _ => rfl⟩
  intro i j x hi hj
  have h := congrArg norm (comparison R (empty hs hc) ha hb i j x ⟨hi.1,hi.2,hj.2⟩)
  rw [norm_mul,norm_mul,A.unit_norm _ _ _ ⟨R.in_source i hi.2,R.in_source j hj.2⟩,
    B.unit_norm _ _ _ ⟨R.in_target i hi.2,R.in_target j hj.2⟩,mul_one,one_mul] at h
  exact h

include hs hc ha hb in
theorem refine_at (x : C) :
    ∃ (i : L) (U : Set X), IsOpen U ∧ x.val ∈ U ∧ U ⊆ R.domain i ∧
      ∀ y, y ∈ C ∩ U → R.coefficient i y = R.coefficient i x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (R.covers x.property)
  obtain ⟨W,hW,hpre⟩ := isOpen_induced_iff.mp
    ((locally R hs hc ha hb i).isOpen_fiber (R.coefficient i x))
  have hx : (⟨x.val,x.property,hi⟩ : ↥(C ∩ R.domain i)) ∈
      (Subtype.val : ↥(C ∩ R.domain i) → X) ⁻¹' W := by rw [hpre];rfl
  refine ⟨i,W ∩ R.domain i,hW.inter (R.isOpen i),⟨hx,hi⟩,inter_subset_right,?_⟩
  intro y hy
  have h : (⟨y,hy.1,hy.2.2⟩ : ↥(C ∩ R.domain i)) ∈
      (Subtype.val : ↥(C ∩ R.domain i) → X) ⁻¹' W := hy.2.1
  rw [hpre] at h
  exact h

end Gauge

end
end ANNS.ChapterIV.SmoothCurve
