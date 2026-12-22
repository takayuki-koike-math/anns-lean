module

public import ANNS.ChapterIII.SerreBilinear
public import ANNS.ChapterIII.DolbeaultTests

/-! # ANNS III.2.132. Compactly supported test forms and the global transpose identity -/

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

def bilinear_c (p q k l : ℕ) :
    P.Form ⊤ p q →ₗ[ℂ] Module.Dual ℂ (compactA Q b k l) where
  toFun v :=
    { toFun := fun w ↦ B.integrate g w.val v
      map_add' := fun w w' ↦ B.add_left g w.val v w'.val
        (.inl ((tests_iff b _).mp w.property)) (.inl ((tests_iff b _).mp w'.property))
      map_smul' := fun c w ↦ B.smul_left g w.val v c }
  map_add' := fun v v' ↦ LinearMap.ext fun w ↦ B.add_right g w.val v v'
    (.inl ((tests_iff b _).mp w.property)) (.inl ((tests_iff b _).mp w.property))
  map_smul' := fun c v ↦ LinearMap.ext fun w ↦ B.smul_right g w.val v c

theorem supports_dbar (w : compactA Q b k l) (v : P.Form ⊤ p q) :
    B.bilinear_c g p q k (l+1) v (dc Q b k l w) +
    (-1:ℂ)^(k+l) * B.bilinear_c g p (q+1) k l (P.dbar ⊤ p q v) w = 0 := by
  obtain ⟨L,hl,hw⟩ := (tests_iff b _).mp w.property
  exact B.integrate_dbar g w.val v hl (.inl hw)

theorem supports_exact_right (w : cycles (dc Q b k) l) (v : P.Form ⊤ p q) :
    B.bilinear_c g p (q+1) k l (P.dbar ⊤ p q v) w.val = 0 := by
  have he := B.supports_dbar g w.val v
  rw [show dc Q b k l w.val = 0 from w.property,map_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))

theorem supports_exact_left (w : compactA Q b k l) (v : cycles (P.dbar ⊤ p) q) :
    B.bilinear_c g p q k (l+1) v.val (dc Q b k l w) = 0 := by
  have he := B.supports_dbar g w v.val
  rwa [show P.dbar ⊤ p q v.val = 0 from v.property,map_zero,LinearMap.zero_apply,
    mul_zero,add_zero] at he

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
