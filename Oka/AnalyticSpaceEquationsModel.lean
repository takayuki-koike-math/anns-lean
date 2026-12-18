module

public import Oka.AnalyticSpaceEquationsGerms
public import Oka.AnalyticSpaceEquationsFunctions
public import Oka.IdealSteinRadical

/-! Analytic local models given entirely by ordinary holomorphic functions on an open subset of a finite-dimensional complex vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence SteinFactor Coordinates
variable {W X Y Z : AnalyticSpace}
variable {I J : Type} [Fintype I] [Fintype J]
variable {V : Opens (Coordinates.space I)}

/-- A finite system of holomorphic equations on an ordinary open subset. -/
structure LocalModel where
  I : Type
  J : Type
  [dim : Fintype I]
  [count : Fintype J]
  U : Opens (I → ℂ)
  equation : J → (I → ℂ) → ℂ
  hol : ∀ j, AnalyticOnNhd ℂ (equation j) U

namespace LocalModel
attribute [instance] dim count

variable (D : LocalModel)

abbrev ambient := OpenPart.space (affineOpen D.U)

def sections (j : D.J) : Coeff D.ambient.R ⊤ :=
  asSection (affineOpen D.U) (D.equation j) (D.hol j)

abbrev ideal := zeroIdeal D.sections

abbrev space := D.ideal.space

theorem zero_iff (x : D.ambient) :
    x ∈ D.ideal.locus ↔ ∀ j, D.equation j x.val.val = 0 := by
  refine ((zero_defines D.sections).zeros_iff D.ambient.T D.ambient.atlas x trivial).trans ?_
  apply forall_congr'
  intro j
  exact iff_of_eq (congrArg (fun z : ℂ => z = 0)
    (asSection_value (affineOpen D.U) (D.equation j) (D.hol j) x))

def ofSections (V : Opens (Coordinates.space I)) (s : J → Coeff (OpenPart.space V).R ⊤) :
    LocalModel where
  I := I
  J := J
  U := domain V
  equation j := asFunction V (s j)
  hol j := analytic V (s j)

theorem sections_eq (s : J → Coeff (OpenPart.space V).R ⊤) :
    (ofSections V s).sections = s := funext fun j => recover V (s j)

theorem space_eq (s : J → Coeff (OpenPart.space V).R ⊤) :
    (ofSections V s).space = (zeroIdeal s).space := by
  change (zeroIdeal (Y := OpenPart.space V) (ofSections V s).sections).space = _
  rw [sections_eq]

end LocalModel
end Oka.Grauert.AnalyticSpace
