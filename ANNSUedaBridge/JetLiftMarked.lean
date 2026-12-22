module

public import ANNSUedaBridge.JetFramePrescribed

/-! # ANNS IV.8.3. The specified frame at order zero and the unchanged first jet. -/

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

variable [T2Space X] (h : interior C = ∅) (ha : A.Order 1)

def centerFrame (ha : A.Order 1) : (A.ueda h).JetSection C 0 := by
  refine ⟨fun i => 1,?_⟩
  intro i j p hi hj
  have he := A.comparison_vanishes (i := i) (j := j) (x := p.val)
    ⟨p.property,hi,hj⟩ h ha
  let q := Ideal.Quotient.mk (ideal C p.val ^ (0+1))
  have e : q (A.pGerm h i j p.val ⟨hi,hj⟩) = q 1 := Ideal.Quotient.eq.mpr he
  change 1 = q (A.pGerm h i j p.val ⟨hi,hj⟩) * 1
  rw [e,map_one,mul_one]

theorem centerFrame_generates : (centerFrame h ha).Generates := fun _ => isUnit_one

variable (L : Line.LiftCover A.domain C K)

omit [T2Space X] in
theorem adjusted_matches (hh : ∀ i x (hi : x ∈ C ∩ L.V i),
    L.entry i x hi.2 - 1 ∈ ideal C x) : A.Matches (A.adjustedSystem L) L.ι := by
  refine ⟨L.sub,?_,fun _ _ _ _ => rfl⟩
  intro i x hx
  let w := germ (A.adjustedSystem L).toCover i x hx.2
  have e : germ A.toCover (L.ι i) x (L.sub i hx.2) = w * L.entry i x hx.2 := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [(L.isOpen i).mem_nhds hx.2] with y hy using A.adjusted_mul L i y hy
  change w - germ A.toCover _ x _ ∈ _
  rw [e,show w - w * L.entry i x hx.2 = -(w * (L.entry i x hx.2 - 1)) by ring,pow_two]
  exact (ideal C x * ideal C x).neg_mem (Ideal.mul_mem_mul
    (germ_mem (A.adjustedSystem L).toCover i x hx) (hh i x hx))

end System

end
end ANNS.ChapterIV.SmoothCurve
