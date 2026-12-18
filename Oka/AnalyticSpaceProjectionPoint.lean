module

public import Oka.AnalyticSpaceProjectionFormula
public import Oka.BaseTensorArbitrary
public import Oka.FibreStalkLinear
public import Oka.TraceTensorModule
public import Oka.AnalyticSpaceValues

/-! Stalkwise projection at a single point of a fibre via scalar extension and tensor interchange. -/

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

abbrev component (p : Y) (x : Fiber f.base p) :=
  let _ := ring Y.T p
  let _ := structureAt Y.scalars N p
  G Y.scalars N p ⊗[stalk Y.R p] TraceTensor.pointModule f.lift p X.scalars x M

def atPoint (p : Y) (x : Fiber f.base p) :
    component f N M p x ≃+ G X.scalars (Tensor.obj ((pull f).obj N) M) x.val := by
  rcases x with ⟨x,hx⟩
  change f.base x = p at hx
  subst p
  let _ := ring Y.T (f.base x)
  let _ := ring X.T x
  let _ := structureAt Y.scalars N (f.base x)
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars ((pull f).obj N) x
  let φ := Ringed.scalar f.lift.σ x
  let _ := φ.toAlgebra
  let u := Ringed.unit f.lift.σ N
  let t := Ringed.stalkMap f.lift.σ Y.scalars X.scalars x u
  let e := BaseTensor.of_extension t (Ringed.unit_tensor f.lift.σ Y.scalars X.scalars x N X.T Y.T)
    (G X.scalars M x)
  exact (TensorProduct.comm (stalk Y.R (f.base x)) (G Y.scalars N (f.base x))
    (BaseTensor.res φ (G X.scalars M x))).toAddEquiv.trans
      ((AddEquiv.ofBijective _ e).trans
        ((TensorProduct.comm (stalk X.R x) (G X.scalars M x)
          (G X.scalars ((pull f).obj N) x)).toAddEquiv.trans
            (Tensor.stalkEquiv ((pull f).obj N) M x).toAddEquiv))

abbrev value (p : Y) (x : Fiber f.base p) (w : G Y.scalars (push f.lift.σ M) p) :
    TraceTensor.pointModule f.lift p X.scalars x M :=
  FibreStalk.toFibre f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) p w x

theorem atPoint_apply (p : Y) (x : Fiber f.base p)
    (s : G Y.scalars N p) (t : G Y.scalars (push f.lift.σ M) p) :
    let _ := ring Y.T p
    let _ := structureAt Y.scalars N p
    atPoint f N M p x (s ⊗ₜ[stalk Y.R p] value f M p x t) =
      FibreStalk.toFibre f.lift.σ Y.scalars X.scalars _ (RingHom.ext f.constants) p
        (morph Y.scalars p (ordinary f N M) (Tensor.stalkEquiv N _ p (pureAt s t))) x := by
  rcases x with ⟨x,hx⟩
  change f.base x = p at hx
  subst p
  let _ := ring Y.T (f.base x)
  let _ := structureAt Y.scalars N (f.base x)
  obtain ⟨U,h,a,b,rfl,rfl⟩ := common_pair s t
  change Tensor.stalkEquiv ((pull f).obj N) M x
    (pureAt (Ringed.stalkMap f.lift.σ Y.scalars X.scalars x (Ringed.unit f.lift.σ N)
      (ComplexStalk.germ Y.scalars N h a))
      (FibreStalk.toFibre f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) _
        (ComplexStalk.germ Y.scalars _ h b) ⟨x,rfl⟩)) = _
  rw [Ringed.on_germ,FibreStalk.germ_formula,Tensor.stalkEquiv_pair,Tensor.stalkEquiv_pair,
    morph_germ,FibreStalk.germ_formula,ordinary_pair]
end Projection
end Oka.Grauert.AnalyticSpace
