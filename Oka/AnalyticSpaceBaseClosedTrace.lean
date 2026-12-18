module

public import Oka.AnalyticSpaceBaseLinear

/-! For a pullback square with proper support, compare the two closed coefficient stalks as complex vector spaces. -/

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
variable (q : ℕ) (z : Z) (h : ProperSupport f.base M)

open IdealFamily ProperBase

abbrev fibreMap :=
  closedMap f.lift g.lift k.lift (commutes sq.w) (Ringed.unit j.lift.σ M)
    X.scalars W.scalars z Z.atlas

def closedLinear :=
  stalkLinear k z (derived (commutes sq.w) (fibreMap sq M z) X.scalars W.scalars q)

include h

theorem closed_bijective : Function.Bijective (closedLinear sq M q z) := by
  let a := commutes sq.w
  let t := fibreMap sq M z
  let l := SupportTrace.equiv f.lift.σ Y.scalars (k.base z) _
    (TraceChange.proper_epi h (toClosed f.lift X.scalars {k.base z} M)) q
  let r := SupportTrace.equiv g.lift.σ Z.scalars z _
    (TraceChange.proper_epi (proper_module sq h)
      (toClosed g.lift W.scalars {z} ((pull j).obj M))) q
  have e : r ∘ closedLinear sq M q z = fibre a t z q ∘ l := by
    funext w
    exact BaseSquare.comparison a t X.scalars W.scalars Y.scalars Z.scalars z
      (TraceChange.proper_epi h (toClosed f.lift X.scalars {k.base z} M))
      (TraceChange.proper_epi (proper_module sq h)
        (toClosed g.lift W.scalars {z} ((pull j).obj M))) q w
  have b : Function.Bijective (fibre a t z q) :=
    bijective_of_match f.lift g.lift k.lift a (Ringed.unit j.lift.σ M)
      X.scalars W.scalars z Z.atlas
      (cartesian_match f.lift g.lift k.lift a (Ringed.unit j.lift.σ M)
        X.scalars W.scalars z Z.atlas Y.atlas (cartesian sq) (fun p => (jets sq p).jets)
          (fun w => Ringed.unit_tensor j.lift.σ X.scalars W.scalars w.val M W.T X.T)) q
  have c : Function.Bijective (r ∘ closedLinear sq M q z) := e.symm ▸ b.comp l.bijective
  refine ⟨fun _ _ u => c.1 (congrArg r u),fun y => ?_⟩
  obtain ⟨x,hx⟩ := c.2 (r y)
  exact ⟨x,r.injective hx⟩

def closedEquiv (h : ProperSupport f.base M) :=
  LinearEquiv.ofBijective (closedLinear sq M q z) (closed_bijective sq M q z h)
end BaseChange
end Oka.Grauert.AnalyticSpace
