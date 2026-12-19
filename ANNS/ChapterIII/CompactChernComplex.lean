module

public import ANNS.ChapterIII.SmoothDolbeaultTests

/-! # ANNS III.2.107. Compactly supported Dolbeault differentials, their formal adjoints and square zero -/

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

variable [T2Space X]

def testD (P : Presentation A V r) (p q : ℕ) :
    Tests P p q →ₗ[ℂ] Tests P p (q+1) :=
  ((anti P ⊤).comp (tests P p q).subtype).codRestrict _ fun u ↦ by
    obtain ⟨K,hk,hu⟩ := test_compact u
    exact ⟨anti_type (test_degree u),K,hk,hu.anti hk.isClosed⟩

def testB (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) :
    Tests P p (q+1) →ₗ[ℂ] Tests P p q :=
  ((antiDag g h ⊤).comp (tests P p (q+1)).subtype).codRestrict _ fun u ↦ by
    obtain ⟨K,hk,hu⟩ := test_compact u
    exact ⟨antiDag_type g h (test_degree u),K,hk,Supported.antiDag g h hu hk.isClosed⟩

theorem testD_val (u : Tests P p q) : (testD P p q u).val = anti P ⊤ u.val := rfl

theorem testB_val (u : Tests P p (q+1)) :
    (testB g h p q u).val = antiDag g h ⊤ u.val := rfl

theorem testD_square (u : Tests P p q) : testD P p (q+1) (testD P p q u) = 0 :=
  Subtype.ext (DFunLike.congr_fun (anti_square P ⊤) u.val)

omit [T2Space X] in
theorem antiDag_square (u : P.MixedForm U) : antiDag g h U (antiDag g h U u) = 0 := by
  have ht : starE g P U (starE g P U (hol h U (starE g P U u))) =
      -hol h U (starE g P U (starE g P U (starE g P U u))) := by
    have he := hol_odd g h (unstarE g P U u)
    rw [inverse_right] at he
    rw [show unstarE g P U u = starE g P U (starE g P U (starE g P U u)) from
      Subtype.ext (funext fun a ↦ unstar_sign (a.val.baseMetric g) (u.val a))] at he
    exact he
  simp only [antiDag,LinearMap.comp_apply,ht,map_neg]
  rw [show ∀ v,hol h U (hol h U v) = 0 from
    fun v ↦ DFunLike.congr_fun (hol_square h U) v,map_zero,neg_zero]

theorem testB_square (u : Tests P p (q+2)) :
    testB g h p q (testB g h p (q+1) u) = 0 := Subtype.ext (antiDag_square g h u.val)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
