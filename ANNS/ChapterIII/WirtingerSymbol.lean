module

public import ANNS.ChapterIII.WindowResolution

/-! # ANNS III.2.107. Real principal symbols of the two parts of the Chern connection -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

abbrev RealSlot (m : ℕ) := Fin m ⊕ Fin m

def axis : RealSlot m → H m
  | .inl i => OneOne.e i
  | .inr i => Complex.I • OneOne.e i

def wedgeLetter (t : Side) : RealSlot m → Bidegree.Alg m
  | .inl i => (1/2:ℂ) • basisGen t i
  | .inr i => ((1/2:ℂ) * phaseD t) • basisGen t i

def wedgeDir (t : Side) (k : RealSlot m) : Module.End ℂ (Coeff m r) where
  toFun v j := wedgeLetter t k * v j
  map_add' v w := funext fun j ↦ mul_add (wedgeLetter t k) (v j) (w j)
  map_smul' c v := funext fun j ↦ mul_smul_comm c (wedgeLetter t k) (v j)

def principal (t : Side) (f : H m → ℂ) (z : H m) (v : Coeff m r) : Coeff m r :=
  ∑ k : RealSlot m, fderiv ℝ f z (axis k) • wedgeDir t k v

theorem real_partial {D : Opens (H m)} (s : Scalar D) (t : Side)
    {z : H m} (hz : z ∈ D) (i : Fin m) :
    (partialOp (direction D) t i s).val z =
      (1/2:ℂ) * (fderiv ℝ s.val z (OneOne.e i) +
        phaseD t * fderiv ℝ s.val z (Complex.I • OneOne.e i)) := by
  change (1/2:ℂ) * ((direction D (OneOne.e i) s).val z +
    phaseD t * (direction D (Complex.I • OneOne.e i) s).val z) = _
  rw [(direction_eq s _ hz).eq_of_nhds,(direction_eq s _ hz).eq_of_nhds]

theorem principal_apply {D : Opens (H m)} (s : Scalar D) (t : Side)
    {z : H m} (hz : z ∈ D) (v : Coeff m r) (i : Fin r) :
    principal t s.val z v i =
      Bidegree.evaluate D z (onForms D t (WithFrame.Connection.scalar D s)) * v i := by
  rw [principal,Fintype.sum_sum_type,Pi.add_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,scalar_eq,onForms,derivative,derive_simple,
    map_sum,evaluate_basic,mul_one,Finset.sum_mul,← Finset.sum_add_distrib,real_partial s t hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ s.val z (OneOne.e j) • (((1/2:ℂ) • basisGen t j) * v i) +
    fderiv ℝ s.val z (Complex.I • OneOne.e j) •
      ((((1/2:ℂ) * phaseD t) • basisGen t j) * v i) = _
  simp only [smul_mul_assoc,smul_smul,← add_smul]
  congr 1
  ring

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
