module

public import ANNS.ChapterIII.L2CurrentColumn

/-! # ANNS III.2.119. L² forms as actual bundle-valued currents by density on chart tests -/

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

open scoped ENNReal
set_option maxHeartbeats 2100000

open LocalDolbeault Positivity TensorProduct
variable (a : P.Inside ⊤)

def testAsForm (v : Tests P p q) : P.Form ⊤ p q :=
  ⟨v.val.val,v.val.property,test_degree v⟩

theorem col_embed (v : Tests P p q) :
    l2Column g h a (embed g h p q v) =
    (P.embedForm ⊤ p q (testAsForm v)).val a :=
  funext (l2Column_embed g h a v)

theorem col_matching (u : L2Forms g h p q) :
    P.CurrentMatching (U := ⊤) (fun a ↦ l2Column g h a u) := by
  intro a b ha hb e
  funext i
  apply action_ext
  intro φ t
  let η := φ ⊗ₜ[ℂ] t
  have H := l2Column_continuous g h ⟨a,ha⟩ p q i η
  have K : Continuous fun v : L2Forms g h p q ↦
      action a.domain (a.transformCurrent b e (l2Column g h ⟨b,hb⟩ v) i) η := by
    simp only [Display.transformCurrent_action]
    exact continuous_finsetSum _ fun j _ ↦ l2Column_continuous g h ⟨b,hb⟩ p q j _
  refine closure_minimal ?_ (isClosed_eq H K) (embed_dense g h p q u)
  rintro _ ⟨v,rfl⟩
  change action a.domain (l2Column g h ⟨a,ha⟩ _ i) η =
    action a.domain (a.transformCurrent b e (l2Column g h ⟨b,hb⟩ _) i) η
  rw [col_embed,col_embed,CurrentForm.change _ a b ha hb e]

def asDistribution (p q : ℕ) : L2Forms g h p q →ₗ[ℂ] P.CurrentForm ⊤ p q where
  toFun u := ⟨fun a ↦ l2Column g h a u,col_matching g h u,
    fun a ha i ↦ l2Column_type g h ⟨a,ha⟩ u i⟩
  map_add' u v := by
    apply CurrentForm.ext
    intro a ha i
    change l2Column g h ⟨a,ha⟩ (u+v) i =
      l2Column g h ⟨a,ha⟩ u i + l2Column g h ⟨a,ha⟩ v i
    simp only [l2Column,writeCoeffs,map_add,add_tmul,Finset.sum_add_distrib]
  map_smul' c u := by
    apply CurrentForm.ext
    intro a ha i
    change l2Column g h ⟨a,ha⟩ (c • u) i = c • l2Column g h ⟨a,ha⟩ u i
    simp only [l2Column,writeCoeffs,map_smul,smul_tmul',Finset.smul_sum]

theorem asDistribution_test (v : Tests P p q) :
    asDistribution g h p q (embed g h p q v) = P.embedForm ⊤ p q (testAsForm v) :=
  Subtype.ext (funext fun a ↦ col_embed g h a v)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem testAsForm_d (v : Tests P p q) :
    P.dbar ⊤ p q (testAsForm v) = testAsForm (testD P p q v) := rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
