module

public import Oka.AnalyticSpacePointSpecialization
public import Oka.AnalyticSpaceBaseFlat
public import Oka.SquareQuotientTest
public import Oka.SquareSupportJets

/-! Epimorphic base change to a reduced point detects surjectivity of specialization with no flatness assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange
variable {W X Y Z : AnalyticSpace}

namespace BaseChange
variable {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ Y} {k : pt ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} (h : ProperSupport f.base M) (q : ℕ)

include h

theorem point_epi_all :
    Epi (change sq q M) ↔ ∀ p, Good f.lift q (k.base p) X.scalars M := by
  let t := commutes sq.w
  let v := Ringed.unit j.lift.σ M
  refine (quotient_epi t v X.scalars W.scalars Y.scalars pt.scalars Y.T pt.T q h
    (proper_module sq h) (pt_closed k).onto).trans ?_
  apply forall_congr'
  intro p
  exact fibre_onto_good f.lift g.lift k.lift t v X.scalars W.scalars p pt.atlas
    (cartesian_match f.lift g.lift k.lift t v X.scalars W.scalars p pt.atlas Y.atlas
      (cartesian sq) (fun z => (jets sq z).jets)
      (fun z => Ringed.unit_tensor j.lift.σ X.scalars W.scalars z.val M W.T X.T)) q
    (point_specialize g q p _)

theorem point_epi :
    Epi (change sq q M) ↔ Good f.lift q (k.base star) X.scalars M :=
  (point_epi_all sq h q).trans
    ⟨fun a => a star,fun a p => Subsingleton.elim star p ▸ a⟩

theorem point_iso (m : Coherent X.R M)
    (l : FlatAlong f.lift M (k.base star) X.scalars) :
    IsIso (change sq q M) ↔ Good f.lift q (k.base star) X.scalars M := by
  constructor
  · intro a
    exact (point_epi sq h q).mp inferInstance
  intro b
  exact base_change sq h m q (fun z => Subsingleton.elim star z ▸ l)
    (fun z => Subsingleton.elim star z ▸ b)
end BaseChange
end Oka.Grauert.AnalyticSpace
