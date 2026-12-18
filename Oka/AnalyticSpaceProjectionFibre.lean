module

public import Oka.AnalyticSpaceProjectionPoint

/-! A finite product of the local tensor isomorphisms computes the projection formula on the whole fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (N M)

open scoped TensorProduct

variable (e : FiniteOver f.base) (p : Y)

def distribute :
    productAt N (push f.lift.σ M) p ≃+
      (∀ x : Fiber f.base p, G X.scalars (Tensor.obj ((pull f).obj N) M) x.val) := by
  let _ := ring Y.T p
  let _ := structureAt Y.scalars N p
  let _ := structureAt Y.scalars (push f.lift.σ M) p
  let _ := (e.finite p).to_subtype
  let _ := Fintype.ofFinite (Fiber f.base p)
  let F := fun x => TraceTensor.pointModule f.lift p X.scalars x M
  let j : G Y.scalars (push f.lift.σ M) p ≃ₗ[stalk Y.R p] ∀ x, F x :=
    FibreStalk.linear f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) e p
  let d := (j.lTensor (G Y.scalars N p)).trans (TensorProduct.piRight
    (stalk Y.R p) (stalk Y.R p) (G Y.scalars N p) (fun x => ↥(F x)))
  exact d.toAddEquiv.trans (AddEquiv.piCongrRight (atPoint f N M p))

theorem distribute_pure (s : G Y.scalars N p) (t : G Y.scalars (push f.lift.σ M) p) :
    distribute f N M e p (pureAt s t) =
      FibreStalk.toFibre f.lift.σ Y.scalars X.scalars _ (RingHom.ext f.constants) p
        (morph Y.scalars p (ordinary f N M) (Tensor.stalkEquiv N _ p (pureAt s t))) :=
  funext fun x => atPoint_apply f N M p x s t

theorem distribute_apply (z : productAt N (push f.lift.σ M) p) :
    distribute f N M e p z =
      FibreStalk.equivalence f.lift.σ Y.scalars X.scalars _ (RingHom.ext f.constants) e p
        (morph Y.scalars p (ordinary f N M) (Tensor.stalkEquiv N _ p z)) := by
  induction z using inductionAt with
  | pure s t => exact distribute_pure f N M e p s t
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

include e in
theorem bijective :
    Function.Bijective (morph Y.scalars p (ordinary f N M)) := by
  let d := FibreStalk.equivalence f.lift.σ Y.scalars X.scalars
    (Tensor.obj ((pull f).obj N) M) (RingHom.ext f.constants) e p
  let j := Tensor.stalkEquiv N (push f.lift.σ M) p
  have h : (d ∘ morph Y.scalars p (ordinary f N M)) ∘ j = distribute f N M e p :=
    funext fun z => (distribute_apply f N M e p z).symm
  rw [← Function.Bijective.of_comp_iff' d.bijective,
    ← Function.Bijective.of_comp_iff _ j.bijective,h]
  exact (distribute f N M e p).bijective
end Projection
end Oka.Grauert.AnalyticSpace
