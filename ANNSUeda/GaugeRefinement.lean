module

public import ANNSUeda.GaugeRigidity

/-! # ANNS IV.8.13. Matching a specified first jet and its unitary transitions. -/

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

/-- On a finite common refinement, scale B by a constant on each patch
to recover both the first jet and the transitions of A. -/
structure Change (A : System C J Ω) (B : System C K Ψ) (L : Type) where
  U : L → Set X
  isOpen : ∀ i, IsOpen (U i)
  covers : C ⊆ ⋃ i,U i
  left : L → J
  right : L → K
  in_left : ∀ i,U i ⊆ A.domain (left i)
  in_right : ∀ i,U i ⊆ B.domain (right i)
  c : L → ℂ
  nonzero : ∀ i,c i ≠ 0
  first : ∀ i x (h : x ∈ C ∩ U i),
    scalar x (c i) * germ B.toCover (right i) x (in_right i h.2) -
      germ A.toCover (left i) x (in_left i h.2) ∈ ideal C x ^ 2
  law : ∀ i j x, x ∈ U i ∩ U j →
    c i * B.transition (right i) (right j) x = A.transition (left i) (left j) x * c j

namespace Gauge

theorem first (R : Main.CommonUnitRefinement B.toCover A.toCover L)
    (i : L) (c : ℂ) {V : Set X} (ho : IsOpen V) (hi : V ⊆ R.domain i)
    (hc : ∀ y,y ∈ C ∩ V → R.coefficient i y = c) (x : X) (hx : x ∈ C ∩ V) :
    scalar x c * R.sourceGerm i x (hi hx.2) - R.targetGerm i x (hi hx.2) ∈ ideal C x ^ 2 := by
  have e : scalar x c - R.coefficientGerm i x (hi hx.2) ∈ ideal C x := by
    apply (mem_centerStalkIdeal_representative _ _ _ _ (fun y => c - R.coefficient i y) rfl).mpr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2)]
      with y hcy hy using sub_eq_zero.mpr (hc y ⟨hcy,hy⟩).symm
  have hm : R.sourceGerm i x (hi hx.2) ∈ ideal C x :=
    germ_mem B.toCover _ _ ⟨hx.1,R.in_source i (hi hx.2)⟩
  rw [R.targetGerm_eq,← sub_mul,sq]
  exact Ideal.mul_mem_mul e hm

variable [T2Space X]

theorem exists_change (hs : Smooth C) (hc : IsCompact C) (ha : A.Order 1) (hb : B.Order 1) :
    ∃ t : Finset C, Nonempty (Change A B ↥t) := by
  classical
  obtain ⟨l,⟨R⟩⟩ := B.toCover.exists_finite_commonUnitRefinement A.toCover hc
  choose k V ho hx hi he using refine_at R hs hc hb ha
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover V ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  let W := fun i : t => V i.val
  let r := fun i : t => k i.val
  let c := fun i : t => R.coefficient (r i) i.val
  have hw : C ⊆ ⋃ i,W i := by
    intro x h
    obtain ⟨y,e⟩ := mem_iUnion.mp (ht h)
    obtain ⟨hy,hyx⟩ := mem_iUnion.mp e
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hyx⟩
  let P := fun i j x =>
    c i * B.transition (R.source (r i)) (R.source (r j)) x =
      A.transition (R.target (r i)) (R.target (r j)) x * c j
  have heq : ∀ i j, ∀ᶠ x in 𝓝ˢ (C ∩ (W i ∩ W j)), P i j x := by
    intro i j
    rw [eventually_nhdsSet_iff_forall]
    intro x h
    have hit := hi i.val h.2.1
    have hjt := hi j.val h.2.2
    have eq := comparison R (empty hs hc) hb ha (r i) (r j) x ⟨h.1,hit,hjt⟩
    rw [he i.val x ⟨h.1,h.2.1⟩,he j.val x ⟨h.1,h.2.2⟩] at eq
    filter_upwards [A.eventually_transition _ _ x ⟨R.in_target (r i) hit,R.in_target (r j) hjt⟩,
      B.eventually_transition _ _ x ⟨R.in_source (r i) hit,R.in_source (r j) hjt⟩] with y ey fy
    unfold P
    rw [ey,fy]
    exact eq
  obtain ⟨U,hu,hsub,hcov,law⟩ := finite_open_gluing_of_eventual_equalities C hc W
    (fun i => ho i.val) hw P heq
  exact ⟨t,⟨⟨U,hu,hcov,fun i => R.target (r i),fun i => R.source (r i),
    fun i => (hsub i).trans ((hi i.val).trans (R.in_target _)),
    fun i => (hsub i).trans ((hi i.val).trans (R.in_source _)),
    c,fun i => R.nonzero _ _ (hi i.val (hx i.val)),
    fun i x h => first R (r i) (c i) (ho i.val) (hi i.val) (he i.val) x
      ⟨h.1,hsub i h.2⟩,law⟩⟩⟩

end Gauge

end
end ANNS.ChapterIV.SmoothCurve
