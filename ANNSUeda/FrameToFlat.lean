module

public import ANNSUeda.UedaLine

/-! # ANNS IV.8.13. From a frame of the Ueda line to exact defining equations. -/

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
variable (A : System C J Ω) (h : interior C = ∅) {V : Set X}
    (ho : IsOpen V) (hc : C ⊆ V) (R : (A.ueda h).Frame V)

def corrected (R : (A.ueda h).Frame V) (i : J) (x : X) := A.coord i x / R.a i x

theorem corrected_eq (i : J) (x : X) (hx : x ∈ A.domain i ∩ V) :
    A.coord i x = A.corrected h R i x * R.a i x :=
  (div_mul_cancel₀ _ (R.ne i x hx)).symm

theorem corrected_hol (i : J) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (A.corrected h R i) (A.domain i ∩ V) :=
  Cartier.hol_div ((A.holomorphic _).mono inter_subset_left) (R.hol i) (R.ne i)

theorem corrected_zero (i : J) (x : X) (hx : x ∈ A.domain i ∩ V) :
    A.corrected h R i x = 0 ↔ x ∈ C := by
  rw [← A.zero_iff i x hx.1,A.corrected_eq h R i x hx,mul_eq_zero,or_iff_left (R.ne i x hx)]

def frameSystem (ho : IsOpen V) (hc : C ⊆ V) (R : (A.ueda h).Frame V) :
    System C J (Ω ∩ V) where
  ambient_isOpen := A.ambient_isOpen.inter ho
  domain i := A.domain i ∩ V
  isOpen i := (A.isOpen i).inter ho
  subordinate i := inter_subset_inter (A.subordinate i) Subset.rfl
  covers x hx := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers hx)
    exact mem_iUnion.mpr ⟨i,hi,hc hx⟩
  coord := A.corrected h R
  holomorphic := A.corrected_hol h R
  zero_iff := A.corrected_zero h R
  generates i x hx := by
    have hw := (A.isOpen i).inter ho
    apply generates_of_local_division A.toCover i hw (A.corrected_hol h R i)
      (fun y hy => (A.corrected_zero h R i y hy.2).mpr hy.1)
      (p := x) ⟨hx.1,hx.2.1,hx.2⟩ hw hx.2 (R.hol i)
    filter_upwards [hw.mem_nhds hx.2] with y hy using A.corrected_eq h R i y hy
  transition := A.transition
  locally_constant i j :=
    (A.locally_constant i j).comp_continuous
      (continuous_inclusion (inter_subset_inter inter_subset_left inter_subset_left))
  unit_norm _ _ _ hx := A.unit_norm _ _ _ ⟨hx.1.1,hx.2.1⟩
  cocycle _ _ _ _ hx := A.cocycle _ _ _ _ ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩

theorem frame_linear : (A.frameSystem h ho hc R).Linear := by
  intro i j x hx
  have e := A.ueda_eq h i j x ⟨hx.1.1,hx.2.1⟩
  rw [A.corrected_eq h R i x hx.1,A.corrected_eq h R j x hx.2] at e
  change A.corrected h R i x = A.transition i j x * A.corrected h R j x
  apply mul_right_cancel₀ (R.ne i x hx.1)
  rw [e,R.eqn i j x ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩]
  ring

theorem linearizes_of_frame (hs : Smooth C) (hk : IsCompact C) (ha : A.Order 1)
    (ht : (A.ueda h).TrivialNear C) : A.Linearizes := by
  obtain ⟨W,hW,hm,_,⟨R⟩⟩ := ht
  have b := A.frame_linear h hW hm R
  obtain ⟨t,⟨F⟩⟩ := Gauge.exists_change hs hk ha (b.order 1)
  exact ⟨t,inferInstance,_,F.system,F.left,rfl,F.aligned,F.linear b⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
