module

public import ANNSUeda.GaugeRefinement

/-! # ANNS IV.8.13. Arbitrary orders with fixed transition functions. -/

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

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem scalar_mul (x : X) (a b : ℂ) : scalar x (a*b) = scalar x a * scalar x b := rfl

namespace Change
variable (F : Change A B L)

def system : System C L (⋃ i,F.U i) where
  ambient_isOpen := isOpen_iUnion F.isOpen
  domain := F.U
  isOpen := F.isOpen
  subordinate i := subset_iUnion F.U i
  covers := F.covers
  coord i x := F.c i * B.coord (F.right i) x
  holomorphic i := contMDiffOn_const.mul ((B.holomorphic _).mono (F.in_right i))
  zero_iff i x hx := by
    rw [mul_eq_zero,or_iff_right (F.nonzero i),B.zero_iff _ _ (F.in_right i hx)]
  generates i x hx := by
    have hu : IsUnit (scalar x (F.c i)) :=
      isUnit_holomorphicAlong_of_value_ne_zero _ x _ (F.nonzero i)
    change Ideal.span {scalar x (F.c i) * germ B.toCover (F.right i) x (F.in_right i hx.2)} = _
    rw [Ideal.span_singleton_mul_left_unit hu]
    exact B.generates _ x ⟨hx.1,F.in_right i hx.2⟩
  transition i j := A.transition (F.left i) (F.left j)
  locally_constant i j :=
    (A.locally_constant (F.left i) (F.left j)).comp_continuous
      (continuous_inclusion (inter_subset_inter (F.in_left i) (F.in_left j)))
  unit_norm i j x hx := A.unit_norm _ _ _ ⟨F.in_left i hx.1,F.in_left j hx.2⟩
  cocycle i j k x hx := A.cocycle _ _ _ _
    ⟨⟨F.in_left i hx.1.1,F.in_left j hx.1.2⟩,F.in_left k hx.2⟩

theorem aligned : A.Matches F.system F.left :=
  ⟨F.in_left,F.first,fun _ _ _ _ => rfl⟩

theorem germ_eq (i : L) (x : X) (h : x ∈ F.U i) :
    germ F.system.toCover i x h =
      scalar x (F.c i) * germ B.toCover (F.right i) x (F.in_right i h) := rfl

theorem order (hb : B.Order m) : F.system.Order m := by
  intro i j x h
  rw [F.germ_eq,F.germ_eq]
  have he : scalar x (A.transition (F.left i) (F.left j) x) * scalar x (F.c j) =
      scalar x (F.c i) * scalar x (B.transition (F.right i) (F.right j) x) := by
    rw [← scalar_mul,← scalar_mul,F.law i j x h.2]
  change scalar x (A.transition (F.left i) (F.left j) x) * _ - _ ∈ _
  rw [← mul_assoc,he,mul_assoc,← mul_sub]
  exact Ideal.mul_mem_left _ _ (hb _ _ x ⟨h.1,F.in_right i h.2.1,F.in_right j h.2.2⟩)

end Change

variable [T2Space X]

theorem System.attains_iff (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1)
    (hm : 0 < m) : A.Attains m ↔ HasOrder C m := by
  refine ⟨System.Attains.exists_order,?_⟩
  rintro ⟨K,Ψ,B,hb⟩
  obtain ⟨t,⟨F⟩⟩ := Gauge.exists_change hs hc ha (hb.mono hm)
  exact ⟨t,_,F.system,F.left,F.aligned,F.order hb⟩

theorem System.infinite_iff (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1) :
    A.Infinite ↔ InfiniteType C :=
  ⟨System.Infinite.infiniteType,fun h n =>
    (System.attains_iff hs hc ha (Nat.succ_pos n)).mpr (h n)⟩

end
end ANNS.ChapterIV.SmoothCurve
