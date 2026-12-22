module

public import ANNS.ChapterIII.SerreWedgeLinearity

/-! # ANNS III.2.121. The bilinear integration map on global smooth forms -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (w : Q.Form ⊤ k l) (v : P.Form ⊤ p q)

variable [T2Space X]

theorem integrable (hs : Compact (Q.asMixed ⊤ k l w) ∨ Compact (P.asMixed ⊤ p q v)) :
    Integrable (Hodge.value g (B.wedge w v)) (dV g) := by
  rcases hs with ⟨K,hk,h⟩|⟨K,hk,h⟩
  · exact Carried.integrable g (B.carried w v (.inl h)) hk
  · exact Carried.integrable g (B.carried w v (.inr h)) hk

omit [T2Space X] in
theorem smul_left (c : ℂ) :
    B.integrate g (c • w) v = c * B.integrate g w v := by
  simp only [integrate,Hodge.integral,fun y ↦ B.density_smul_left g w v c y trivial,
    integral_const_mul]

omit [T2Space X] in
@[simp] theorem zero_left : B.integrate g (0 : Q.Form ⊤ k l) v = 0 := by
  simpa only [zero_smul,zero_mul] using B.smul_left g (0 : Q.Form ⊤ k l) v 0

theorem add_left (w' : Q.Form ⊤ k l)
    (hs : Compact (Q.asMixed ⊤ k l w) ∨ Compact (P.asMixed ⊤ p q v))
    (ht : Compact (Q.asMixed ⊤ k l w') ∨ Compact (P.asMixed ⊤ p q v)) :
    B.integrate g (w + w') v = B.integrate g w v + B.integrate g w' v := by
  simp only [integrate,Hodge.integral,fun y ↦ B.density_add_left g w v w' y trivial]
  exact integral_add (B.integrable g _ _ hs) (B.integrable g _ _ ht)

omit [T2Space X] in
theorem smul_right (c : ℂ) :
    B.integrate g w (c • v) = c * B.integrate g w v := by
  simp only [integrate,Hodge.integral,fun y ↦ B.density_smul_right g w v c y trivial,
    integral_const_mul]

omit [T2Space X] in
@[simp] theorem zero_right : B.integrate g w (0 : P.Form ⊤ p q) = 0 := by
  simpa only [zero_smul,zero_mul] using B.smul_right g w (0 : P.Form ⊤ p q) 0

theorem add_right (v' : P.Form ⊤ p q)
    (hs : Compact (Q.asMixed ⊤ k l w) ∨ Compact (P.asMixed ⊤ p q v))
    (ht : Compact (Q.asMixed ⊤ k l w) ∨ Compact (P.asMixed ⊤ p q v')) :
    B.integrate g w (v + v') = B.integrate g w v + B.integrate g w v' := by
  simp only [integrate,Hodge.integral,fun y ↦ B.density_add_right g w v v' y trivial]
  exact integral_add (B.integrable g _ _ hs) (B.integrable g _ _ ht)

def bilinear [CompactSpace X] (p q k l : ℕ) :
    P.Form ⊤ p q →ₗ[ℂ] Module.Dual ℂ (Q.Form ⊤ k l) where
  toFun v :=
    { toFun := fun w ↦ B.integrate g w v
      map_add' := fun w w' ↦ B.add_left g w v w' (.inr ⟨_,isCompact_univ,
        fun _ _ he ↦ (he trivial).elim⟩) (.inr ⟨_,isCompact_univ,fun _ _ he ↦ (he trivial).elim⟩)
      map_smul' := fun c w ↦ B.smul_left g w v c }
  map_add' := fun v v' ↦ LinearMap.ext fun w ↦ B.add_right g w v v' (.inl ⟨_,isCompact_univ,
    fun _ _ he ↦ (he trivial).elim⟩) (.inl ⟨_,isCompact_univ,fun _ _ he ↦ (he trivial).elim⟩)
  map_smul' := fun c v ↦ LinearMap.ext fun w ↦ B.smul_right g w v c

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
