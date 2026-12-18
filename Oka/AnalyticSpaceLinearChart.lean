module

public import Oka.AnalyticSpaceLinearLocus

/-! Passing from the matrix classification to the universal linear form of a local presentation. -/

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

variable (k : Generates M s) (t : Relators s j r)

def universal (k : Generates M s) (t : Relators s j r) : Form M (space r) :=
  ⟨base r,(form_of_solution k t (lands r) (solution r)).exists.choose⟩

include k t

theorem universal_value (i : I) :
    (universal k t).read ((lands r).mono j) (s i) = values r i :=
  (form_of_solution k t (lands r) (solution r)).exists.choose_spec i

theorem represents (a : Form M T) (h : Lands a.over V) :
    ∃! u : T ⟶ space r, (universal k t).reindex u = a := by
  obtain ⟨u,⟨p,w⟩,_⟩ := classify h (a.satisfies h t)
  have c : (universal k t).reindex u = a := by
    apply Form.read_ext p k (((lands r).mono j).comp u) (h.mono j)
    intro i
    rw [Form.read_natural (universal k t) ((lands r).mono j),universal_value]
    exact w i
  refine ⟨u,c,?_⟩
  intro v e
  apply unique ((congrArg Form.over e).trans p.symm)
  intro i
  rw [← universal_value k t i,← Form.read_natural (universal k t) ((lands r).mono j),
    ← Form.read_natural (universal k t) ((lands r).mono j)]
  exact Form.read_eq (e.trans c.symm) _ _ _

def chart (k : Generates M s) (t : Relators s j r) : (problem M).Chart where
  domain := V
  source := space r
  universal := universal k t
  inside := lands r
  represents := represents k t

omit k t [Fintype I] [Fintype J] in
theorem local_models (m : Coherent Y.R M) : (problem M).LocallyRepresentable := by
  intro y
  obtain ⟨U,V,j,h,I,J,_,_,s,r,b,c⟩ := Restriction.presented m y
  exact ⟨chart b c,h⟩
end LinearSpace.MatrixChart
end Oka.Grauert.AnalyticSpace
