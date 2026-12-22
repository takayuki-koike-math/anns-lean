module

public import ANNSUeda.UedaFrame

/-! # ANNS IV.8.13. The first-order condition is the identity of the comparison transitions on the curve. -/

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

variable {J K L : Type} {Ω Ψ : Set X}
  {A : System C J Ω} {B : System C K Ψ}

variable [T2Space X]
namespace System
variable (A : System C J Ω) (h : interior C = ∅)

def pGerm (i j : J) (x : X) (hx : x ∈ A.domain i ∩ A.domain j) : Stalk x :=
  Main.scalarPointGerm _ ((A.isOpen i).inter (A.isOpen j)) ((A.ueda h).g i j)
    ((A.ueda h).hol i j) x hx

theorem pGerm_eq (i j : J) (x : X) (hx : x ∈ A.domain i ∩ A.domain j) :
    scalar x (A.transition i j x) * germ A.toCover j x hx.2 - germ A.toCover i x hx.1 =
      ((1 - A.pGerm h i j x hx) * scalar x (A.transition i j x)) * germ A.toCover j x hx.2 := by
  rw [mul_assoc,sub_mul,one_mul]
  congr 1
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X), A.coord i y =
    (A.ueda h).g i j y * (A.transition i j x * A.coord j y)
  rw [nhdsSet_singleton]
  filter_upwards [((A.isOpen i).inter (A.isOpen j)).mem_nhds hx,A.eventually_transition i j x hx]
    with y hy hd
  rw [← hd]
  exact A.ueda_eq h i j y hy

theorem order_iff_on_center :
    A.Order 1 ↔ ∀ i j x,x ∈ C ∩ (A.domain i ∩ A.domain j) → (A.ueda h).g i j x = 1 := by
  constructor
  · intro ho i j x hx
    have hv := ho i j x hx
    rw [A.pGerm_eq h i j x hx.2] at hv
    have ha := (Main.mul_generator_mem_square_iff (ideal C x)
      (germ A.toCover j x hx.2.2) (A.generates j x ⟨hx.1,hx.2.2⟩)
      (cancel_germ h A.toCover j x hx.2.2) _).mp hv
    have hh := (mem_holomorphicVanishingIdeal _ _).mp
      (centerStalkIdeal_le_maximal _ _ _ hx.1 ha) x (mem_singleton _)
    rw [map_mul,map_sub,map_one] at hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (A.transition_ne i j x hx.2))).symm
  · intro he i j x hx
    have hh : 1 - A.pGerm h i j x hx.2 ∈ ideal C x := by
      apply (mem_centerStalkIdeal_representative _ _ _ _
        (fun y => 1 - (A.ueda h).g i j y) rfl).mpr
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (((A.isOpen i).inter (A.isOpen j)).mem_nhds hx.2)] with y hy hg
      exact sub_eq_zero.mpr (he i j y ⟨hy,hg⟩).symm
    rw [A.pGerm_eq h i j x hx.2,show 1+1 = (2:ℕ) by rfl,pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hh)
      (germ_mem A.toCover j x ⟨hx.1,hx.2.2⟩)

end System

end
end ANNS.ChapterIV.SmoothCurve
