module

public import ANNS.ChapterIII.SerreUniformBound

/-! # ANNS III.2.132. Continuity on both test spaces, without a compactness assumption -/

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

theorem integral_continuous (p q : ℕ) (w : compactA Q b k l) :
    Continuous (fun v : C.Global p q ↦ B.integrate g w.val (C.readForm p q v)) := by
  obtain ⟨M,hm,hs⟩ := (tests_iff b _).mp w.property
  let f := ((B.bilinear_c g p q k l).flip w).comp (C.readForm p q).toLinearMap
  exact B.continuous_integral_family g C w.val ⟨M,hm⟩ (ContinuousLinearMap.id ℂ _) f
    (fun _ ↦ rfl) (fun _ ↦ .inl hs)

variable (D : Cover Q) (L : CompactExhaustion X)

theorem integralLF_continuous (k l : ℕ) (v : P.Form ⊤ p q) :
    Continuous (fun w : D.LF k l L ↦ B.integrate g (D.readForm k l w.val) v) := by
  let f := (B.bilinear_c g p q k l v).comp (D.compactForm k l L b).toLinearMap
  apply (D.lf_continuous_iff k l L f).mpr
  intro j
  let e := f.comp (D.insertStage k l L j).toLinearMap
  let c := (-1:ℂ)^((k+l)*(p+q))
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : Continuous (c • e) := by
    apply B.flip.continuous_integral_family g D v (Cover.stageSet L j)
      (D.Stage k l L j).subtypeL
    · intro w
      exact (B.integrate_flip g (D.readForm k l w.val) v).symm
    · intro w
      right
      have hw := (restrict_iff (D.readForm k l w.val) (Cover.outside (Cover.stageSet L j))).mp
        w.property
      simp only [Cover.outside,Opens.coe_mk,compl_compl] at hw
      exact hw
  have he := ht.const_smul c⁻¹
  change Continuous ⇑(c⁻¹ • c • e) at he
  rw [inv_smul_smul₀ hc] at he
  exact he

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
