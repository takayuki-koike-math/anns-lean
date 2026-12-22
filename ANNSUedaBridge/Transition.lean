module

public import ANNSUedaBridge.Patches

/-! # ANNS V.4.6. The unitary transitions and order on the normal jet windows. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

namespace Family

variable (F : Family A) [T2Space X]
def rho (i j : Z) := A.transition (F.box i).index (F.box j).index

theorem constant (i j : Z) (z : Z) (hi : z ∈ F.U i) (hj : z ∈ F.U j) :
    ∀ᶠ y in 𝓝 z.val,F.rho i j y = F.rho i j z.val :=
  A.eventually_transition _ _ _ ⟨F.domain hi,F.domain hj⟩

theorem flat : F.patches.Unitary F.rho where
  flat := {
    unit := fun _ _ _ hi hj => A.unit_norm _ _ _ ⟨F.domain hi,F.domain hj⟩
    constant := fun i j z hi hj =>
      continuous_subtypeVal.continuousAt.eventually (F.constant i j z hi hj)
    chain := fun _ _ _ _ hi hj hk =>
      A.cocycle _ _ _ _ ⟨⟨F.domain hi,F.domain hj⟩,F.domain hk⟩ }
  constant := F.constant

theorem order (ha : A.Order m) : F.patches.Order F.rho m := by
  intro i j z hi hj
  let a := (F.box i).index
  let b := (F.box j).index
  have h₁ : z.val ∈ A.domain a := F.domain hi
  have h₂ : z.val ∈ A.domain b := F.domain hj
  have h := ha a b z.val ⟨z.property,h₁,h₂⟩
  have he : ideal Z z.val = Ideal.span {germ A.toCover a z.val h₁} :=
    (A.generates a z.val ⟨z.property,h₁⟩).symm
  rw [he,Ideal.span_singleton_pow] at h
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp h
  obtain ⟨g,hg,hh⟩ := d.property
  rw [nhdsSet_singleton] at hh
  refine ⟨g,good.mpr hh.self_of_nhds,?_⟩
  have hval := congrArg Subtype.val hd
  change ((fun y => A.transition a b z.val * A.coord b y - A.coord a y) :
    Filter.Germ (𝓝ˢ ({z.val} : Set X)) ℂ) =
      (A.coord a : Filter.Germ (𝓝ˢ ({z.val} : Set X)) ℂ) ^ (m+1) * d.val at hval
  rw [← hg] at hval
  change ((fun y => A.transition a b z.val * A.coord b y - A.coord a y) :
    Filter.Germ (𝓝ˢ ({z.val} : Set X)) ℂ) =
      ((fun y => A.coord a y ^ (m+1) * g y) : Filter.Germ (𝓝ˢ ({z.val} : Set X)) ℂ) at hval
  have hl := Filter.Germ.coe_eq.mp hval
  rw [nhdsSet_singleton] at hl
  filter_upwards [F.constant i j z hi hj,F.equation hi,F.equation hj,hl] with y ht ha' hb' hv
  rw [ht,ha',hb']
  exact hv

end Family

end
end ANNS.ChapterV.Surface
