module

public import ANNSUedaBridge.Transition
public import ANNS.ChapterIII.JetAnalyticOrder

/-! # ANNS V.4.6. Realizing germs of unit multiples on actual open domains. -/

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

open NormalJet Ueda

namespace Family
variable (F : Family A) (u : Z → X → ℂ)

/-- The common ambient domain is allowed to shrink. Its intersection
with the center must stay inside the original window. -/
def region (i : Z) : Set X :=
  interior {x | x ∈ A.domain (F.box i).index ∧
    (∀ h : x ∈ Z,(⟨x,h⟩ : Z) ∈ F.U i) ∧
    ∃ c : X → ℂ, (modelAtlas X).Good c x ∧ c x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, u i y = A.coord (F.box i).index y * c y}

def Replaces : Prop := ∀ i (z : Z), z ∈ F.U i → ∃ c : X → ℂ,
    (modelAtlas X).Good c z.val ∧ c z.val = 1 ∧
    ∀ᶠ y in 𝓝 z.val, u i y = F.patches.w i y * c y

variable {F u} {i : Z}

theorem region_sub (F : Family A) (u : Z → X → ℂ) (i : Z) :
    F.region u i ⊆ A.domain (F.box i).index := fun _ h => (interior_subset h).1

theorem region_center (h : z.val ∈ F.region u i) : z ∈ F.U i :=
  (interior_subset h).2.1 z.property

theorem Replaces.contains (hu : F.Replaces u) (hi : z ∈ F.U i) : z.val ∈ F.region u i := by
  apply mem_interior_iff_mem_nhds.mpr
  obtain ⟨D,hD,he⟩ := isOpen_induced_iff.mp (F.U i).isOpen
  have hz : z.val ∈ D := show z ∈ Subtype.val ⁻¹' D by rw [he]; exact hi
  obtain ⟨c,hc,ho,h⟩ := hu i z hi
  have h' : ∀ᶠ y in 𝓝 z.val, u i y = A.coord (F.box i).index y * c y := by
    filter_upwards [h,F.equation hi] with y hy hy'
    rw [hy,hy']
  filter_upwards [(A.isOpen _).mem_nhds (F.domain hi),hD.mem_nhds hz,hc.near,
      hc.continuousAt.eventually_ne (ho.trans_ne one_ne_zero),h'.eventually_nhds]
      with x hx hd hc' hn he'
  refine ⟨hx,fun h => ?_,c,hc',hn,he'⟩
  change (⟨x,h⟩ : Z) ∈ (F.U i : Set Z)
  rw [← he]
  exact hd

theorem region_hol (F : Family A) (u : Z → X → ℂ) (i : Z) :
    ContMDiffOn I₂ 𝓘(ℂ) ∞ (u i) (F.region u i) := by
  intro x hx
  obtain ⟨ha,_,c,hc,_,he⟩ := interior_subset hx
  have hg := (A.holomorphic _).contMDiffAt ((A.isOpen _).mem_nhds ha)
  exact ((hg.mul (good.mp hc)).congr_of_eventuallyEq he).contMDiffWithinAt

theorem region_zero (h : x ∈ F.region u i) : u i x = 0 ↔ x ∈ Z := by
  obtain ⟨ha,_,c,_,hc,he⟩ := interior_subset h
  rw [he.self_of_nhds,mul_eq_zero,or_iff_left hc,A.zero_iff _ x ha]

end Family

end
end ANNS.ChapterV.Surface
