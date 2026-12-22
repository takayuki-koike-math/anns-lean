module

public import ANNS.ChapterIII.PointwiseNakano
public import ANNS.ChapterIII.SharpCauchy

/-! # ANNS III.2.108. The pointwise inverse exists and acts on each fibre -/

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

/-- Pointwise positive definiteness in the prescribed bidegree. -/
def PositiveA (p q : ℕ) : Prop :=
  ∀ (a : P.Inside ⊤) (z : a.val.domain) (w : Coeff a.val.dim r),
    (∀ i, ofType p q (w i)) → w ≠ 0 →
    let A := (a.val.baseMetric g).m z
    let M := evalM z r (h.M a.val)
    0 < fiber A M (fiberA A (thetaValue h a z) w) w

set_option maxRecDepth 4096 in
theorem positive_point (hp : PositiveA g h p q) (x : X) :
    L2Existence.Strict (atA g h p q x) := by
  intro u hu
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q x u
  rw [atA_apply,atFibre_inner,testA_val]
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have hn := atFibre_vanish g h v a z
  rw [show a.val.e.symm z = x from a.val.e.left_inv (a.val.source ha)] at hn
  have he := hp a z (values v.val a z) (fun i ↦
    evaluate_type (test_degree v _ a.property i) z.property) (mt hn.mpr hu)
  rw [point_chart g h _ _ a ha,pointPair,nakano_values]
  dsimp only at he
  unfold z at he
  exact he

def inverseA (hp : PositiveA g h p q) (x : X) : Module.End ℂ (Fibre g h p q x) :=
  (positive_point g h hp x).inverse

theorem inverseA_left (hp : PositiveA g h p q) (x : X) (v : Fibre g h p q x) :
    inverseA g h hp x (atA g h p q x v) = v :=
  (positive_point g h hp x).left v

theorem inverseA_right (hp : PositiveA g h p q) (x : X) (v : Fibre g h p q x) :
    atA g h p q x (inverseA g h hp x v) = v :=
  (positive_point g h hp x).right v

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
