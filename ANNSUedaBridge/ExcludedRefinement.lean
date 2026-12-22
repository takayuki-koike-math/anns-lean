module

public import ANNSUedaBridge.RaisedSystem

/-! # ANNS V.4.6. Higher order on these windows contradicts finite type on the original curve. -/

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

open NormalJet

namespace Family
variable [T2Space X] {F : Family A} {u : Z → X → ℂ}

theorem Replaces.order (h : F.Replaces u) (hr : ∀ i j (z : Z), z ∈ F.U i → z ∈ F.U j →
    DvdAt (modelAtlas X) (F.patches.w i) (m+1)
      (fun y => F.rho i j y * u j y - u i y) z.val) :
    h.system.Order m := by
  intro i j x hx
  let z : Z := ⟨x,hx.1⟩
  have hi : z ∈ F.U i := region_center (F := F) (u := u) hx.2.1
  have hj : z ∈ F.U j := region_center (F := F) (u := u) hx.2.2
  obtain ⟨d,hd,he⟩ := hr i j z hi hj
  let a := (F.box i).index
  have h₁ : x ∈ A.domain a := F.domain hi
  have hgen : ideal Z x = Ideal.span {germ A.toCover a x h₁} :=
    (A.generates a x ⟨hx.1,h₁⟩).symm
  rw [hgen,Ideal.span_singleton_pow]
  apply Ideal.mem_span_singleton.mpr
  refine ⟨coefficient x d hd,?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X),F.rho i j x * u j y - u i y =
    A.coord a y ^ (m+1) * d y
  rw [nhdsSet_singleton]
  filter_upwards [he,F.constant i j z hi hj,F.equation hi] with y hy ht hi'
  change F.rho i j y * u j y - u i y = _ at hy
  rw [ht,hi'] at hy
  exact hy

theorem excluded (F : Family A) (hn : ¬ HasOrder Z (m+1)) :
    ¬ ∃ u : Z → X → ℂ, F.Replaces u ∧ ∀ i j (z : Z), z ∈ F.U i → z ∈ F.U j →
      DvdAt (modelAtlas X) (F.patches.w i) ((m+1)+1)
        (fun y => F.rho i j y * u j y - u i y) z.val := by
  rintro ⟨u,hu,hr⟩
  exact hn ⟨Z,_,hu.system,hu.order hr⟩

end Family

end
end ANNS.ChapterV.Surface
