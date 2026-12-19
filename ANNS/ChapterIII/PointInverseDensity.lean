module

public import ANNS.ChapterIII.PointInverseEnergy
public import ANNS.ChapterIII.TopDegreeNormDensity

/-! # ANNS III.2.110. Inverse-energy density of an arbitrary element of the actual Hilbert fibre -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096

variable (g' : Fundamental.Metric b)

theorem positive_top_succ (q : ℕ) (hp : h.IsPositive) :
    PositiveA g h n (q+1) := by
  by_cases e : q+1 ≤ n
  · exact top_positive g h e (Nat.succ_pos q) hp
  intro a z w hw hn
  exfalso
  apply hn
  funext i
  refine type_induction (fun v ↦ v = 0) ?_ rfl ?_ ?_ (hw i)
  · intro J K
    have ht := Fintype.card_le_of_injective _ K.injective
    rw [Fintype.card_fin,Fintype.card_fin] at ht
    exact (e (ht.trans (dim_target a.val.admitted z.property.1 b).le)).elim
  · intro u v hu hv
    rw [hu,hv,zero_add]
  intro c u hu
  rw [hu,smul_zero]

def inverseEnergy (hp : h.IsPositive) (x : X) (u : Fibre g h n (q+1) x) : ℝ :=
  (⟪inverseA g h (positive_top_succ g h q hp) x u,u⟫_ℂ).re

theorem inverse_test (hp : h.IsPositive) (x : X) (u : Tests P n (q+1)) :
    ∃ v : Tests P n (q+1),
      atA g h n (q+1) x (atFibre g h n (q+1) x v) = atFibre g h n (q+1) x u ∧
      inverseEnergy g h hp x (atFibre g h n (q+1) x u) = (point g h v.val u.val x).re := by
  obtain ⟨v,hv⟩ := atFibre_onto g h n (q+1) x
    (inverseA g h (positive_top_succ g h q hp) x (atFibre g h n (q+1) x u))
  refine ⟨v,by rw [hv,inverseA_right],?_⟩
  rw [inverseEnergy,← hv,← inner_conj_symm,Complex.conj_re,atFibre_inner]

theorem formula_186 (hp : h.IsPositive) (he : Dominates g' g) (x : X)
    (u : Fibre g h n (q+1) x) :
    ratio g g' x * inverseEnergy g' h hp x (changeFibre g h g' n (q+1) x u) ≤
      inverseEnergy g h hp x u := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h n (q+1) x u
  obtain ⟨v,hv,h1⟩ := inverse_test g h hp x u
  obtain ⟨w,hw,h2⟩ := inverse_test g' h hp x u
  rw [changeFibre_apply,h1,h2]
  exact ratio_real_le g g' x (inverse_pair_decreases g h g' hp he hv hw)

theorem formula_186_eq (hp : h.IsPositive) (x : X) (u : Fibre g h n 1 x) :
    ratio g g' x * inverseEnergy g' h hp x (changeFibre g h g' n 1 x u) =
      inverseEnergy g h hp x u := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h n 1 x u
  obtain ⟨v,hv,h1⟩ := inverse_test g h hp x u
  obtain ⟨w,hw,h2⟩ := inverse_test g' h hp x u
  rw [changeFibre_apply,h1,h2,← Complex.re_ofReal_mul]
  have he := inverse_pair_equal g h g' hp hv hw
  rw [← ratio_det g g' x,mul_comm (ratio g g' x : ℂ),mul_assoc] at he
  exact congrArg Complex.re (mul_left_cancel₀ (g.property.1 x).det_pos.ne' he)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
