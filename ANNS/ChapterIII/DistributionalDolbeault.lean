module

public import ANNS.ChapterIII.MaximalGraphFacts
public import ANNS.ChapterIII.UniformDolbeaultEstimate

/-! # ANNS III.2.107. The maximal distributional Dolbeault complex on Hilbert completions -/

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

def dolbeaultPair (p q : ℕ) : GraphCore.Pair (Tests P p q) (Tests P p (q+1))
    (L2Forms g h p q) (L2Forms g h p (q+1)) where
  j := embed g h p q
  k := embed g h p (q+1)
  a := testD P p q
  b := testB g h p q
  ibp u v := by
    rw [embed_inner,embed_inner,testD_val,testB_val]
    exact (anti_formal g h v.val u.val (Or.inl (test_compact v))).symm

/-- The domain is defined by distributional differentiation against every
smooth compactly supported test, using the formal adjoint, on any metric. -/
def dolbeault (p q : ℕ) : Operator.Map (L2Forms g h p q) (L2Forms g h p (q+1)) :=
  (dolbeaultPair g h p q).maximal

theorem weak_iff (u : L2Forms g h p q) (v : L2Forms g h p (q+1)) :
    (u,v) ∈ (dolbeault g h p q).graph ↔
      ∀ a : Tests P p (q+1), ⟪embed g h p (q+1) a,v⟫_ℂ =
        ⟪embed g h p q (testB g h p q a),u⟫_ℂ :=
  (dolbeaultPair g h p q).maximal_graph (embed_dense g h _ _) _ _

theorem dolbeault_dense (p q : ℕ) :
    Dense ((dolbeault g h p q).domain : Set (L2Forms g h p q)) :=
  (dolbeaultPair g h p q).maximal_dense (embed_dense g h _ _) (embed_dense g h _ _)

theorem dolbeault_closed (p q : ℕ) : (dolbeault g h p q).IsClosed :=
  maximal_closed (dolbeaultPair g h p q) (embed_dense g h _ _)

theorem smooth_in_domain (a : Tests P p q) :
    (embed g h p q a,embed g h p (q+1) (testD P p q a)) ∈ (dolbeault g h p q).graph :=
  maximal_test (dolbeaultPair g h p q) (embed_dense g h _ _) _

theorem dolbeault_complex (p q : ℕ) :
    (dolbeault g h p q).toFun.range ≤ (dolbeault g h p (q+1)).ker :=
  maximal_complex (dolbeaultPair g h p q) (dolbeaultPair g h p (q+1))
    (embed_dense g h _ _) (embed_dense g h _ _) rfl (testB_square g h)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
