module

public import ANNS.ChapterIII.DisplayGram
public import ANNS.ChapterIII.UniformFibreMetric

/-! # ANNS III.2.107. Weighted energy of coefficient arrays as a jointly continuous positive form -/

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

theorem entry_vector (a : P.Inside ⊤) (z : H a.val.dim)
    (v : Slot a.val.dim r p q → ℂ) (w : Coeff a.val.dim r) :
    entry g h a z (vector v) w =
      ∑ i,v i * entry g h a z (unit i) w := by
  simp only [vector,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem entry_vector' (a : P.Inside ⊤) (z : H a.val.dim)
    (v : Coeff a.val.dim r) (w : Slot a.val.dim r p q → ℂ) :
    entry g h a z v (vector w) =
      ∑ i,conj (w i) * entry g h a z v (unit i) := by
  simp only [vector,map_sum,map_smulₛₗ,smul_eq_mul]

def formEnergy (a : P.Inside ⊤) (z : H a.val.dim) (v : Slot a.val.dim r p q → ℂ) : ℝ :=
  factor g a.val.e z * (entry g h a z (vector v) (vector v)).re

theorem cont_energy {I Z : Type} [Fintype I] [TopologicalSpace Z] {D : Set Z}
    (d : Z → ℝ) (M : I → I → Z → ℂ) (hd : ContinuousOn d D)
    (hm : ∀ i j, ContinuousOn (M i j) D) :
    ContinuousOn (fun y : Z × (I → ℂ) ↦ d y.1 *
      (∑ i,y.2 i * ∑ j,conj (y.2 j) * M i j y.1).re) (D ×ˢ univ) := by
  have hc : ContinuousOn (Prod.fst : Z × (I → ℂ) → _) (D ×ˢ univ) := continuous_fst.continuousOn
  have hv (i : I) : ContinuousOn (fun y : Z × (I → ℂ) ↦ y.2 i) (D ×ˢ univ) :=
    ((continuous_apply i).comp continuous_snd).continuousOn
  refine (hd.comp hc fun _ hn ↦ hn.1).mul (Complex.continuous_re.comp_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ (hv i).mul
      (continuousOn_finsetSum _ fun j _ ↦ ?_)))
  exact (Complex.continuous_conj.comp_continuousOn (hv j)).mul
    ((hm i j).comp hc fun _ hn ↦ hn.1)

theorem formEnergy_cont (a : P.Inside ⊤) (p q : ℕ) :
    ContinuousOn (Function.uncurry (formEnergy g h a (p := p) (q := q)))
      ((a.val.domain : Set _) ×ˢ univ) := by
  change ContinuousOn (fun y : H a.val.dim × (Slot a.val.dim r p q → ℂ) ↦
    formEnergy g h a y.1 y.2) _
  simp only [formEnergy,entry_vector]
  simp only [entry_vector']
  exact cont_energy (factor g a.val.e)
    (fun i j : Slot a.val.dim r p q ↦ fun z ↦ entry g h a z (unit i) (unit j))
    ((factor_smooth g a.val.admitted).continuousOn.mono inter_subset_left)
    (fun _ _ ↦ (entry_smooth g h a _ _).continuousOn)

theorem formEnergy_pos (z : H a.val.dim) (hz : z ∈ a.val.domain)
    (v : Slot a.val.dim r p q → ℂ) (hv : v ≠ 0) : 0 < formEnergy g h a z v := by
  have hn : vector v ≠ 0 := by
    intro he
    apply hv
    funext i
    rw [← coord_vector v i,he,map_zero,Pi.zero_apply]
  exact mul_pos (factor_pos g a.val.admitted hz.1) (Complex.pos_iff.mp
    (fiber_pos ((a.val.baseMetric g).pos z hz) (h.eval_posDef a.val ⟨z,hz⟩) hn)).1

theorem formEnergy_smul (z : H a.val.dim) (v : Slot a.val.dim r p q → ℂ) (c : ℝ) :
    formEnergy g h a z ((c : ℂ) • v) = c ^ 2 * formEnergy g h a z v := by
  have he : vector ((c : ℂ) • v) = (c : ℂ) • vector v := by
    simp only [vector,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  simp only [formEnergy,he,map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
    Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
