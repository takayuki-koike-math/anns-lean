module

public import ANNS.ChapterIII.SerreComponentContinuity

/-! # ANNS III.2.132. Multiplication by a display cutoff into the LF space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤)
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame

variable (c : Cut a)

def cutLinear (p q : ℕ) : C.Global p q →ₗ[ℂ] C.Global p q where
  toFun := cutAction C a c
  map_add' v w := by
    apply (C.readForm p q).injective
    apply Form.point_ext
    intro b x hx _ i
    rw [map_add,Form.point_add,cut_everywhere C a c _ b hx,cut_everywhere C a c _ b hx,
      cut_everywhere C a c _ b hx,map_add,Form.point_add,smul_add]
  map_smul' z v := by
    apply (C.readForm p q).injective
    apply Form.point_ext
    intro b x hx _ i
    rw [RingHom.id_apply,map_smul,Form.point_smul,cut_everywhere C a c _ b hx,
      cut_everywhere C a c _ b hx,map_smul,Form.point_smul,smul_comm]

def cutGlobal (p q : ℕ) : C.Global p q →L[ℂ] C.Global p q where
  toLinearMap := cutLinear C a c p q
  cont := by
    apply C.continuous_of_points p q (cutLinear C a c p q)
    intro b x hx i d
    change Continuous (fun v => d (Form.point (C.readForm p q (cutAction C a c v)) b x i))
    simp only [cut_everywhere C a c _ b hx,map_smul]
    exact (C.point_continuous p q b hx i d).const_smul (c.val x : ℂ)

theorem cutGlobal_fixed (v : C.Global p q) :
    cutGlobal C a c p q v ∈ C.fixed p q ⟨_,c.compact⟩ := by
  apply (C.fixed_iff p q _ _).mpr
  intro b x hx hn i
  change Form.point (C.readForm p q (cutAction C a c v)) b x i = 0
  rw [cut_everywhere C a c _ b hx,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport c.val from hn),
    Complex.ofReal_zero,zero_smul]

def sliceTest (p q : ℕ) : C.Global p q →L[ℂ] C.LF p q L where
  toLinearMap := (cutGlobal C a c p q).toLinearMap.codRestrict (C.compact p q) fun v =>
    ⟨⟨_,c.compact⟩,cutGlobal_fixed C a c v⟩
  cont := continuous_lf_of_carried C L _ (cutGlobal C a c p q).continuous c.compact
    (cutGlobal_fixed C a c)

theorem slice_point (v : C.Global p q) (b : P.Display) {x : X} (hx : x ∈ b.base) (i : Fin r) :
    atLF C L p q b x i (sliceTest C L a c p q v) =
      (c.val x : ℂ) • Form.point (C.readForm p q v) b x i :=
  cut_everywhere C a c v b hx i

theorem slice_carried (v : C.Global p q) :
    sliceTest C L a c p q v ∈ carried C L p q a.val.base :=
  ⟨⟨_,c.compact⟩,c.within_base,cutGlobal_fixed C a c v⟩

theorem slice_preserves {U : Opens X} {v : C.LF p q L} (hv : v ∈ carried C L p q U) :
    sliceTest C L a c p q (C.into p q L v) ∈ carried C L p q U := by
  obtain ⟨K,hK,e⟩ := hv
  refine ⟨K,hK,(C.fixed_iff p q K _).mpr ?_⟩
  intro b x hx hn i
  exact (slice_point C L a c _ b hx i).trans (by
    rw [(C.fixed_iff p q K _).mp e b x hx hn i,smul_zero])

end ANNS.ChapterIII.SupportDuality


