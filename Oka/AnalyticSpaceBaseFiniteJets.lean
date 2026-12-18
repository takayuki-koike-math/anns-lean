module

public import Oka.AnalyticSpaceBaseFibreFormula
public import Oka.AnalyticSpaceBaseArtin

/-! Every jet of the ordinary comparison for a finite direct image is bijective. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R)
variable (h : IsProperMap f.base) (e : FiniteOver f.base)
include h e

theorem finite_jets (p : Z) (n : ℕ) :
    let _ := ring Y.T (k.base p)
    let _ := ring Z.T p
    let _ := structureAt Y.scalars (push f.lift.σ M) (k.base p)
    let _ := structureAt Z.scalars (push g.lift.σ ((pull j).obj M)) p
    Function.Bijective (BaseTensor.compare (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars p
      (plain (commutes sq.w) (Ringed.unit j.lift.σ M))) (stalk Z.R p ⧸ maximal Z.T p ^ n)) := by
  let _ := ring Y.T (k.base p)
  let _ := ring Z.T p
  let e' := finite_over sq h e
  let _ := (e.finite (k.base p)).to_subtype
  let _ := (e'.finite p).to_subtype
  let a := commutes sq.w
  let v := Ringed.unit j.lift.σ M
  let N := (pull j).obj M
  let _ := structureAt Y.scalars (push f.lift.σ M) (k.base p)
  let _ := structureAt Z.scalars (push g.lift.σ N) p
  exact BaseTensor.compare_product (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars p (plain a v))
    (P := fun x => TraceTensor.pointModule f.lift (k.base p) X.scalars x M)
    (Q := fun z => TraceTensor.pointModule g.lift p W.scalars z N)
    (Equiv.ofBijective (BaseSquare.onFibre a p) (bijective sq p))
    (FibreStalk.linear f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) e (k.base p))
    (FibreStalk.linear g.lift.σ Z.scalars W.scalars N (RingHom.ext g.constants) e' p)
    (BaseSquare.pointMap f.lift g.lift k.lift a v X.scalars W.scalars p)
    (fun x z => plain_fibre sq v p z x) _
    (fun z => moduleTest f.lift g.lift k.lift a v X.scalars W.scalars p z _
      ((jets sq p).jets z n)
      (Ringed.unit_tensor j.lift.σ X.scalars W.scalars z.val M W.T X.T))
end BaseChange
end Oka.Grauert.AnalyticSpace
