module

public import Oka.AnalyticSpaceLinearAmbient

/-! The analytic zero locus of the universal relation matrix represents solutions on every test space over the given open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension StalkModule Stein.Thickening LocalRank


namespace LinearSpace.MatrixChart
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {j : V ≤ U} {r : J → Row Y.R I V}
variable {f : T ⟶ Y} {z : I → Coeff T.R ⊤}

def ideal (r : J → Row Y.R I V) : ClosedIdeal (ambient V I) :=
  Coordinates.zeroIdeal (equations r (inside V I) (axes V I))

abbrev space (r : J → Row Y.R I V) := (ideal r).space

abbrev base (r : J → Row Y.R I V) : space r ⟶ Y := (ideal r).inclusion ≫ proj V I

theorem lands (r : J → Row Y.R I V) : Lands (base r) V :=
  (inside V I).comp (ideal r).inclusion

def values (r : J → Row Y.R I V) (i : I) : Coeff (space r).R ⊤ :=
  pull (ideal r).inclusion.lift.σ ⊤ (axes V I i)

theorem solution (r : J → Row Y.R I V) :
    equations r (lands r) (values r) = 0 := by
  funext l
  exact (equations_natural r (inside V I) (axes V I) (ideal r).inclusion l).trans
    (Coordinates.zero_pull _ l)

theorem unique {a b : T ⟶ space r} (e : a ≫ base r = b ≫ base r)
    (w : ∀ i, pull a.lift.σ ⊤ (values r i) = pull b.lift.σ ⊤ (values r i)) :
    a = b := by
  apply (cancel_mono (ideal r).inclusion).mp
  exact ext ((Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm)) w

theorem pull_comp_eq {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z}
    (k : f ≫ g = p) (s : Coeff Z.R ⊤) :
    pull f.lift.σ ⊤ (pull g.lift.σ ⊤ s) = pull p.lift.σ ⊤ s := by
  subst p
  rfl

set_option maxHeartbeats 90000 in
theorem classify (h : Lands f V) (e : equations r h z = 0) :
    ∃! a : T ⟶ space r, a ≫ base r = f ∧ ∀ i, pull a.lift.σ ⊤ (values r i) = z i := by
  obtain ⟨p,b,c⟩ := pair h z
  subst f
  have d : (ideal r).Killed p := by
    apply (Coordinates.zero_iff _ _).mpr
    intro l
    rw [← equations_natural r (inside V I) (axes V I) p l,funext c]
    exact congrFun e l
  obtain ⟨a,k,_⟩ := ((ideal r).factor_iff p).mpr d
  have t : a ≫ base r = p ≫ proj V I :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ proj V I) k)
  have v (i) : pull a.lift.σ ⊤ (values r i) = z i :=
    (pull_comp_eq k (axes V I i)).trans (c i)
  exact ⟨a,⟨t,v⟩,fun _ l => unique (l.1.trans t.symm) fun i => (l.2 i).trans (v i).symm⟩
end LinearSpace.MatrixChart
end Oka.Grauert.AnalyticSpace
