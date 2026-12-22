module

public import ANNS.ChapterIII.SerreDensityUniform

/-! # ANNS III.2.132. A common compact support gives continuity of the integral -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open Dolbeault ANNS.NonnegativeCohomology

open FormTopology
variable (C : Cover P)

variable (w : Q.Form ⊤ k l) (M : Compacts X)

omit [T2Space X] in
theorem uniform_bound (v : C.Global p q)
    (h : Supported (Q.asMixed ⊤ k l w) M ∨
      Supported (P.asMixed ⊤ p q (C.readForm p q v)) M) :
    ‖B.integrate g w (C.readForm p q v)‖ ≤
      ‖B.compactDensity g C w p q M v‖ * (dV g).real (M : Set X) := by
  have he := Carried.value_zero g (B.carried w (C.readForm p q v) h)
  rw [integrate,Hodge.integral,← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact norm_setIntegral_le_of_norm_le_const M.isCompact.measure_lt_top fun y hy ↦
    (B.compactDensity g C w p q M v).norm_coe_le_norm ⟨y,hy⟩

omit [T2Space X] in
theorem continuous_integral_family {E : Type} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (u : E →L[ℂ] C.Global p q)
    (f : E →ₗ[ℂ] ℂ) (hf : ∀ x, f x = B.integrate g w (C.readForm p q (u x)))
    (hs : ∀ x, Supported (Q.asMixed ⊤ k l w) M ∨
      Supported (P.asMixed ⊤ p q (C.readForm p q (u x))) M) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero]
  refine squeeze_zero_norm (fun x ↦ (congrArg norm (hf x)).le.trans
    (B.uniform_bound g C w M (u x) (hs x))) ?_
  have ht := (((B.compactDensity_continuous g C w p q M).comp u.continuous).norm.tendsto 0).mul_const
    ((dV g).real (M : Set X))
  simpa only [Function.comp_apply,map_zero,norm_zero,zero_mul] using ht

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
