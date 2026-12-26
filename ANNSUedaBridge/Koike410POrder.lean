module

public import ANNSUedaBridge.Koike410PDiscrepancy

/-! # ANNS V.4.10. The reciprocal coordinates give a unitary system of order one -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

open Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve
namespace Ruled

local notation "E₂" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable [T2Space X] [T2Space Y] [Nonempty Y]
    (b : A.Pure 1) (D : Presentation B J L)

variable (f : FlatPrimitive.Flat D.U (slope D))

omit [Nonempty Y] in
include f in
theorem constant_near (i j : J) (z : Total D)
    (hz : z ∈ (chart D i).source ∩ (chart D j).source) :
    ∀ᶠ p in 𝓝 z, multiplier D i j p = multiplier D i j z :=
  (continuous_base D).continuousAt.eventually
    (f.constant j i (base D z) (base_mem hz.2) (base_mem hz.1))

def system (f : FlatPrimitive.Flat D.U (slope D)) :
    letI := surface b D
    letI := manifold b D
    ANNS.ChapterIV.SmoothCurve.System (range (infinity D)) J (domains D) := by
  letI := surface b D
  letI := manifold b D
  exact {
    toCover := definingCover b D
    transition := multiplier D
    locally_constant := by
      intro i j
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro z
      obtain ⟨W,hW,ho,hz⟩ := mem_nhds_iff.mp (constant_near D f i j z.val z.property)
      exact ⟨_,ho.preimage continuous_subtypeVal,hz,fun p hp => hW hp⟩
    unit_norm := fun i j z h => f.unit j i _ (base_mem h.2) (base_mem h.1)
    cocycle := by
      intro i j k z h
      rw [mul_comm]
      exact f.chain k j i _ (base_mem h.2) (base_mem h.1.2) (base_mem h.1.1) }

theorem order_one :
    letI := surface b D
    letI := manifold b D
    (system b D f).Order 1 := by
  let := surface b D
  let := manifold b D
  intro i j z hz
  let C := definingCover b D
  let U := (chart D i).source ∩ (chart D j).source
  have h : z ∈ U := hz.2
  have ho : IsOpen U := (chart D i).open_source.inter (chart D j).open_source
  let a := Main.scalarPointGerm U ho (translate D i j) (translate_hol (D := D) b i j) z h
  let q := scalar z (multiplier D i j z)
  let w := germ C i z hz.2.1
  let v := germ C j z hz.2.2
  have eq : q * v - w = q * a * (w * v) := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [ho.mem_nhds h,constant_near D f i j z h] with p hp e
    change multiplier D i j z * equation D j p - equation D i p =
      multiplier D i j z * translate D i j p * (equation D i p * equation D j p)
    rw [← e,discrepancy hp.1 hp.2]
  change q * v - w ∈ ideal (range (infinity D)) z ^ 2
  rw [eq,sq]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
    (germ_mem C i z ⟨hz.1,hz.2.1⟩) (germ_mem C j z ⟨hz.1,hz.2.2⟩))

include f in
theorem has_order :
    letI := surface b D
    letI := manifold b D
    HasOrder (range (infinity D)) 1 := by
  let := surface b D
  let := manifold b D
  exact ⟨_,_,system b D f,order_one b D f⟩

end Ruled

end Projective

end
end ANNS.ChapterV.Affine
