module

public import Oka.AnalyticSpaceCategory
public import Oka.AnalyticStalkNoetherian

/-! The Noetherian local algebras and their residue maps, and locality of every morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

abbrev LocalRing (X : AnalyticSpace) (x : X) := stalk X.R x

scoped instance localComm (X : AnalyticSpace) (x : X) : CommRing (X.LocalRing x) :=
  StalkRing.ring X.T x

scoped instance localNoetherian (X : AnalyticSpace) (x : X) :
    IsNoetherianRing (X.LocalRing x) := StalkRing.noetherian X.T X.atlas x

scoped instance localRing (X : AnalyticSpace) (x : X) :
    IsLocalRing (X.LocalRing x) := StalkRing.isLocal X.T X.atlas x

abbrev scalarAt (X : AnalyticSpace) (x : X) : ℂ →+* X.LocalRing x :=
  (global X.R x).comp X.scalars

abbrev residue (X : AnalyticSpace) (x : X) : X.LocalRing x →+* ℂ :=
  StalkRing.eval X.T x

theorem eval_constants {U : Type} [TopologicalSpace U] {A : Functions U}
    {R : TopCat.Sheaf RingCat.{0} (TopCat.of U)} {T : Thickening R A}
    {d : ℂ →+* Coeff R ⊤} (p : Presented T d) (x : U) (s : ℂ) :
    StalkRing.eval T x (global R x (d s)) = s := by
  obtain ⟨Y,_,B,b,i,μ,h⟩ := p x
  exact (congrArg (StalkRing.eval T x) (h.constants.self_of_nhds s).symm).trans
    ((h.residue.self_of_nhds _).trans (AnalyticGerm.rep_const b s).eval)

theorem residue_scalar (X : AnalyticSpace) (x : X) (s : ℂ) :
    X.residue x (X.scalarAt x s) = s :=
  eval_constants X.presented x s

theorem maximal_iff (x : X) (s : X.LocalRing x) :
    s ∈ IsLocalRing.maximalIdeal (X.LocalRing x) ↔ X.residue x s = 0 := by
  rw [← StalkRing.maximal_eq X.T X.atlas x]
  exact mem_maximal X.T s

theorem Hom.local (f : Hom X Y) (x : X) : IsLocalHom (f.stalkMap x) := by
  constructor
  intro s hs
  exact (StalkRing.unit_iff Y.T Y.atlas s).mpr (by
    rw [← f.residue x]
    exact (StalkRing.unit_iff X.T X.atlas _).mp hs)

theorem Hom.comap (f : Hom X Y) (x : X) :
    Ideal.comap (f.stalkMap x) (maximal X.T x) = maximal Y.T (f.base x) :=
  local_pullAt f.lift x
end Oka.Grauert.AnalyticSpace
