module

public import ANNSUedaBridge.JetLiftType

/-! # ANNS IV.8.3. The order-m obstruction and the reciprocal in (311)–(312). -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K : Type} {Ω Ψ : Set X} {m n : ℕ}
variable {A : System C J Ω} {B : System C K Ψ}
namespace System

variable (A) {i j : J} {x : X} (hx : x ∈ C ∩ (A.domain i ∩ A.domain j))

/-- (311) at one point with a chosen holomorphic lift f of the leading coefficient. -/
def Leading (m : ℕ) (f : Stalk x) : Prop :=
  scalar x (A.transition i j x) * germ A.toCover j x hx.2.2 - germ A.toCover i x hx.2.1 -
    f * germ A.toCover i x hx.2.1 ^ (m+1) ∈ ideal C x ^ (m+2)

theorem exists_leading (ho : A.Order m) : ∃ f : Stalk x, A.Leading hx m f := by
  have he := ho i j x hx
  rw [show ideal C x = Ideal.span {germ A.toCover i x hx.2.1} from
    (A.generates i x ⟨hx.1,hx.2.1⟩).symm,Ideal.span_singleton_pow] at he
  obtain ⟨f,hf⟩ := Ideal.mem_span_singleton'.mp he
  refine ⟨f,?_⟩
  unfold Leading
  change f * germ A.toCover i x hx.2.1 ^ (m+1) = _ at hf
  rw [hf,sub_self]
  exact Ideal.zero_mem _

variable [T2Space X] (h : interior C = ∅)

theorem comparison_vanishes (ho : A.Order m) :
    A.pGerm h i j x hx.2 - 1 ∈ ideal C x ^ m := by
  let w := germ A.toCover i x hx.2.1
  let v := scalar x (A.transition i j x) * germ A.toCover j x hx.2.2
  let p := A.pGerm h i j x hx.2
  have e : w = p * v := A.comparison_relation h i j x hx.2
  have he : (p-1)*w = -(p*(v-w)) := by rw [e];ring
  apply (mul_generator_mem_power_succ_iff _ w (A.generates i x ⟨hx.1,hx.2.1⟩)
    (cancel_germ h _ _ _ _) _ m).mp
  change (p-1) * w ∈ _
  rw [he]
  exact (ideal C x ^ (m+1)).neg_mem (Ideal.mul_mem_left _ _ (ho i j x hx))

/-- The minus sign of the reciprocal in (312). -/
theorem reciprocal_312 (ho : A.Order m) (hm : 0 < m) {f : Stalk x}
    (hf : A.Leading hx m f) :
    A.pGerm h i j x hx.2 - (1 - f * germ A.toCover i x hx.2.1 ^ m) ∈
      ideal C x ^ (m+1) := by
  let w := germ A.toCover i x hx.2.1
  let v := scalar x (A.transition i j x) * germ A.toCover j x hx.2.2
  let p := A.pGerm h i j x hx.2
  have e : w = p * v := A.comparison_relation h i j x hx.2
  have he : (p-(1-f*w^m))*w =
      -((p-1)*(v-w)) - (v-w-f*w^(m+1)) := by
    rw [pow_succ]
    linear_combination -e
  have hs : p-1 ∈ ideal C x := by
    simpa only [pow_one] using (Ideal.pow_le_pow_right hm
      (A.comparison_vanishes hx h ho))
  apply (mul_generator_mem_power_succ_iff _ w (A.generates i x ⟨hx.1,hx.2.1⟩)
    (cancel_germ h _ _ _ _) _ (m+1)).mp
  change (p-(1-f*w^m)) * w ∈ _
  rw [he]
  refine (ideal C x ^ (m+2)).sub_mem ((ideal C x ^ (m+2)).neg_mem ?_) hf
  rw [pow_succ']
  exact Ideal.mul_mem_mul hs (ho i j x hx)

end System

end
end ANNS.ChapterIV.SmoothCurve
