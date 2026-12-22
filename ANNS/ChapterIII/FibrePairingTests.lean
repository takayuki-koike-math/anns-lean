module

public import ANNS.ChapterIII.RieszTestExtension
public import ANNS.ChapterIII.WindowFrame
public import ANNS.ChapterIII.L2SectionUnique

/-! # ANNS III.2.113. Testing a measurable section of any finite-rank bundle -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

def TestMeasurable (f : ∀ x,Fibre g h p q x) : Prop :=
  ∀ v : Tests P p q,AEStronglyMeasurable (fun x ↦ ⟪f x,atFibre g h p q x v⟫_ℂ) (dV g)

theorem Represents.test_measurable {u : L2Forms g h p q} {f : ∀ x,Fibre g h p q x}
    (hf : Represents g h u f) : TestMeasurable g h f := fun v ↦
  (Represents.pair g h hf (represents_test g h v)).1.aestronglyMeasurable

variable {f : ∀ x,Fibre g h p q x} (hf : TestMeasurable g h f)
    (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) (dV g))

include hf hi in
theorem test_inner_integrable (v : Tests P p q) :
    Integrable (fun x ↦ ⟪f x,atFibre g h p q x v⟫_ℂ) (dV g) := by
  refine (hi.add (embed_square g h v).1).mono' (hf v) ?_
  exact Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans (by
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖ - ‖atFibre g h p q x v‖)])

def testFunctional (hf : TestMeasurable g h f)
    (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) (dV g)) : Tests P p q →ₗ[ℂ] ℂ where
  toFun v := ∫ x,⟪f x,atFibre g h p q x v⟫_ℂ ∂dV g
  map_add' v w := by
    simp only [map_add,inner_add_right]
    exact integral_add (test_inner_integrable g h hf hi v) (test_inner_integrable g h hf hi w)
  map_smul' c v := by
    simp only [map_smul,inner_smul_right,integral_const_mul,RingHom.id_apply,smul_eq_mul]

theorem testFunctional_bound (v : Tests P p q) :
    ‖testFunctional g h hf hi v‖ ^ 2 ≤ (∫ x,‖f x‖ ^ 2 ∂dV g) * ‖embed g h p q v‖ ^ 2 := by
  obtain ⟨hd,he⟩ := embed_square g h v
  rw [← he]
  exact weighted_cauchy (test_inner_integrable g h hf hi v) hi hd
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (Eventually.of_forall fun x ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq (mul_pow _ _ 2))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
