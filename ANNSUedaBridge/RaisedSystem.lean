module

public import ANNSUedaBridge.Replacement

/-! # ANNS V.4.6. Each replacement defines an actual system on an ambient neighborhood. -/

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

open Ueda

def coefficient (x : X) (c : X → ℂ) (h : (modelAtlas X).Good c x) : Stalk x :=
  ⟨(c : Filter.Germ (𝓝ˢ ({x} : Set X)) ℂ),c,rfl,by
    rw [nhdsSet_singleton]
    exact h.near.mono (fun _ h' => good.mp h')⟩

namespace Family
variable {F : Family A} {u : Z → X → ℂ}

theorem region_gen (i : Z) (x : X) (hx : x ∈ Z ∩ F.region u i) :
    Ideal.span {(Main.scalarPointGerm (F.region u i) isOpen_interior (u i)
      (F.region_hol u i) x hx.2)} = ideal Z x := by
  obtain ⟨ha,_,c,hc,hn,he⟩ := interior_subset hx.2
  have hu : IsUnit (coefficient x c hc) :=
    isUnit_holomorphicAlong_of_value_ne_zero _ x _ hn
  have h : Main.scalarPointGerm (F.region u i) isOpen_interior (u i)
      (F.region_hol u i) x hx.2 =
      germ A.toCover (F.box i).index x ha * coefficient x c hc := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    exact he
  rw [h,mul_comm,Ideal.span_singleton_mul_left_unit hu]
  exact A.generates _ x ⟨hx.1,ha⟩

namespace Replaces

def system (h : F.Replaces u) : System Z Z (⋃ i,F.region u i) where
  ambient_isOpen := isOpen_iUnion fun _ => isOpen_interior
  domain := F.region u
  isOpen _ := isOpen_interior
  subordinate i := subset_iUnion _ i
  covers x hx := mem_iUnion.mpr ⟨⟨x,hx⟩,h.contains (F.mem ⟨x,hx⟩)⟩
  coord := u
  holomorphic := F.region_hol u
  zero_iff _ _ hx := region_zero hx
  generates := region_gen
  transition := F.rho
  locally_constant i j :=
    (A.locally_constant (F.box i).index (F.box j).index).comp_continuous
      (continuous_inclusion (inter_subset_inter (F.region_sub u i) (F.region_sub u j)))
  unit_norm i j x hx := A.unit_norm _ _ x ⟨F.region_sub u i hx.1,F.region_sub u j hx.2⟩
  cocycle i j k x hx := A.cocycle _ _ _ x
    ⟨⟨F.region_sub u i hx.1.1,F.region_sub u j hx.1.2⟩,F.region_sub u k hx.2⟩

end Replaces
end Family

end
end ANNS.ChapterV.Surface
