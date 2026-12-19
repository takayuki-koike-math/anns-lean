module

public import ANNS.ChapterIII.ExtendDisplayForm

/-! # ANNS III.2.107. Matrix units for a fixed bidegree, including zero-rank cases -/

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

open TensorProduct Positivity


abbrev Slot (m r p q : ℕ) := Fin r × Index p m × Index q m

def unit (i : Slot m r p q) : Coeff m r :=
  Pi.single i.1 (monomial i.2.1 i.2.2)

def coord (i : Slot m r p q) : Coeff m r →ₗ[ℂ] ℂ :=
  ((exteriorBasis m).coord (code i.2.1 i.2.2)).comp (LinearMap.proj i.1)

theorem coord_unit (i j : Slot m r p q) :
    coord i (unit j) = if i = j then 1 else 0 := by
  rcases i with ⟨i,J,K⟩
  rcases j with ⟨l,L,N⟩
  change (exteriorBasis m).repr ((Pi.single l (monomial L N) : Coeff m r) i) (code J K) = _
  by_cases hil : i = l
  · subst l
    rw [Pi.single_eq_same,monomial_basis,Module.Basis.repr_self,Finsupp.single_apply]
    simp [code_eq,eq_comm]
  · simp [hil]

def vector (c : Slot m r p q → ℂ) : Coeff m r :=
  ∑ i, c i • unit i

theorem coord_vector (c : Slot m r p q → ℂ) (i : Slot m r p q) :
    coord i (vector c) = c i := by
  simp [vector,map_sum,coord_unit]

theorem expand {v : Coeff m r} (hv : ∀ j, ofType p q (v j)) :
    vector (fun i : Slot m r p q ↦ coord i v) = v := by
  funext i
  have e := congrArg (TensorProduct.lid ℂ (Bidegree.Alg m)) (formula_93 (hv i))
  simp only [map_sum,lid_tmul,readCoeff_apply,smul_eq_mul,mul_one,one_smul] at e
  simp only [vector,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,unit,Pi.single_apply,
    smul_ite,smul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ↓reduceIte]
  exact e

theorem expand_test (a : P.Inside ⊤) (z : a.val.domain) (u : Tests P p q) :
    vector (fun i : Slot a.val.dim r p q ↦ coord i (values u.val a z)) = values u.val a z :=
  expand fun i ↦ evaluate_type (test_degree u _ _ i) z.property

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
