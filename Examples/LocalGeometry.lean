import ANNS.ChapterIII.LocalGeometry

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open TopologicalSpace CategoryTheory CategoryTheory.Limits
open ANNS.ChapterII.Ringed
open scoped Classical ENat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

variable {R T : LocRingSpC} {x : R.space} {A : Set R.space} {n : ℕ}
    (h : IsComplexSpace R)

-- III.2.37, arbitrary ideals of local rings, including nonreduced spaces.
include h in
example (I : Ideal (LocalRing R x)) :
    germIdeal R x (zeroGerm h I) = I.radical :=
  theorem_2_37 h I

include h in
example (J : DefiningIdeal R) (hj : J.IsCoherent) :
    vanishing R J.support = radical J := theorem_2_37_sheaf h J hj

-- III.2.163 and the comparison used in III.2.164.
include h in
example (ha : AnalyticSubset R A) : (vanishing R A).IsCoherent :=
  theorem_2_163 h ha

example (J : DefiningIdeal R) (Z : Set J.base) :
    (TopCat.Sheaf.pullback AddCommGrpCat J.j).obj (IdealComparison.onAmbient J Z) ≅
      IdealComparison.onClosed J Z :=
  IdealComparison.inverseImage J Z

-- III.2.38
example (f : R ⟶ T) :
    Reduction.map f ≫ Reduction.inclusion T = Reduction.inclusion R ≫ f :=
  Reduction.map_comp f

example (J : DefiningIdeal R) : Reduction.object J.object ≅ (radical J).object :=
  Reduction.chart J

example (k : ℕ) :
    Reduction.object (Atlas.DoublePoint.power k).object ≅ (Atlas.DoublePoint.power 0).object :=
  Reduction.thick k

-- III.2.39
open Branches

include h in
example (P : SetGerm R x) (hp : Analytic R x P) :
    ∃! s : Finset (SetGerm R x), s.sup id = P ∧
      (∀ Q ∈ s, Branches.Irreducible R x Q) ∧ Irredundant s :=
  local_decomposition h hp

example : (components Node.space (analytic_top Node.space Node.origin)).card = 2 :=
  NodeBranches.branches_card

-- III.2.40 and III.2.41
open Dimension

include h in
example (p : R.space) :
    IsLeast (EquationCounts R p ⊤) (localDim R p) := least_equations h trivial

example (p : R.space) (hp : ModeledAt R p n) :
    localDim R p = n := Dimension.smooth hp

example (p : (Reduction.object R).space) :
    localDim (Reduction.object R) p = localDim R (Reduction.topology R p) :=
  reduction_local p

example : ConnectedSpace Mixed.M.object.space ∧
    localDim Mixed.M.object Mixed.vertex = 2 ∧
    localDim Mixed.M.object (Mixed.onLine 1) = 1 ∧
    ¬ Dimension.Pure Mixed.M.object 2 :=
  ⟨Mixed.connected,Mixed.vertex_dim,Mixed.line_dim one_ne_zero,Mixed.not_pure 2⟩
