module

public import ANNS.ChapterIII.NakanoEstimate
public import ANNS.ChapterIII.NakanoBidegrees
public import ANNS.ChapterIII.NakanoFiberOperator

/-! # ANNS III.2.106. ANNS III.2.106 on E-valued (p,q)-forms, with the curvature operator in every fibre -/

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

open NormalCoordinates

def typedOp (D : Module.End ℂ (P.MixedForm U)) (p q : ℕ)
    (he : ∀ {v : P.MixedForm U}, P.ofDegree p q v.val → P.ofDegree p q (D v).val) :
    Module.End ℂ (P.Form U p q) where
  toFun v := ⟨(D (P.asMixed U p q v)).val,(D (P.asMixed U p q v)).property,
    he (v := P.asMixed U p q v) v.property.2⟩
  map_add' v w := Subtype.ext (congrArg (fun t : P.MixedForm U ↦ t.val) ((congrArg D
    (map_add (P.asMixed U p q) v w)).trans (map_add D _ _)))
  map_smul' c v := Subtype.ext (congrArg (fun t : P.MixedForm U ↦ t.val) ((congrArg D
    (map_smul (P.asMixed U p q) c v)).trans (map_smul D _ _)))

def laplace (U : Opens X) (p q : ℕ) := typedOp (box g h U) p q (box_type g h)
def laplacePrime (U : Opens X) (p q : ℕ) := typedOp (boxPrime g h U) p q (boxPrime_type g h)
def curvatureA (U : Opens X) (p q : ℕ) := typedOp (nakano g h U) p q (nakano_type g h)

theorem typed_identity (hg : g.Kahler) (U : Opens X) (p q : ℕ) :
    laplace g h U p q = laplacePrime g h U p q + curvatureA g h U p q := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg (fun t : P.MixedForm U ↦ t.val) (DFunLike.congr_fun (formula_177 g h hg U) (P.asMixed U p q v))

theorem curvatureA_value (u : P.Form U p q) (a : P.Inside U) (z : a.val.domain) :
    values (P.asMixed U p q (curvatureA g h U p q u)) a z =
      fiberA ((a.val.baseMetric g).m z) (thetaValue h a z) (values (P.asMixed U p q u) a z) :=
  nakano_values g h _ _ _

/-- ANNS III.2.106, (177) and (178) for the stated bidegree. -/
theorem theorem_2_106 [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    (hg : g.Kahler) (p q : ℕ) :
    (∀ U, laplace g h U p q = laplacePrime g h U p q + curvatureA g h U p q) ∧
      ∀ u : P.Form ⊤ p q, Compact (P.asMixed ⊤ p q u) →
      (∫ x, point g h (P.asMixed ⊤ p q (curvatureA g h ⊤ p q u)) (P.asMixed ⊤ p q u) x ∂dV g) ≤
        ((l2Norm g h (P.asMixed ⊤ p (q+1) (P.dbar ⊤ p q u)) ^ 2 +
          l2Norm g h (antiDag g h ⊤ (P.asMixed ⊤ p q u)) ^ 2 : ℝ) : ℂ) :=
  ⟨fun U ↦ typed_identity g h hg U p q,fun _ hu ↦ formula_178 g h hg hu⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
