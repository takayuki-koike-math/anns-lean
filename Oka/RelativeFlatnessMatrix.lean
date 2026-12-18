module

public import Oka.RelativeFlatnessClass

/-! The local ideal of the class of a presentation matrix modulo its sandwich products. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

omit [Fintype I] [Fintype J] in
def rowVector (X : AnalyticSpace) (T : J → I → Coeff X.R ⊤) : Sec (tuples X.R (J × I)) ⊤ :=
  fun z : J × I => T z.1 z.2

omit [Fintype I] [Fintype J] in
def rowColumns (X : AnalyticSpace) (T : J → I → Coeff X.R ⊤) :
    I × J → Sec (tuples X.R (J × I)) ⊤ :=
  fun p (z : J × I) => T z.1 p.1 * T p.2 z.2

def matrixIdeal (X : AnalyticSpace) (T : J → I → Coeff X.R ⊤) : IdealFamily.Ideals X.R :=
  sectionIdeal (action (quotientMap (rowColumns X T)) ⊤ (rowVector X T))

theorem matrix_local (X : AnalyticSpace) (T : J → I → Coeff X.R ⊤) :
    IdealFamily.Local (matrixIdeal X T) :=
  section_local (quotient_coherent (tuples_coherent X.coherent) _) _

theorem matrix_mem (X : AnalyticSpace) (T : J → I → Coeff X.R ⊤) (x : X) (r : X.LocalRing x) :
    r ∈ matrixIdeal X T x ↔ r • vector (values X T x) ∈
      Submodule.span (X.LocalRing x) (Set.range (Depth.columns (values X T x))) := by
  have e : values X (fun j => rowColumns X T j) x = Depth.columns (values X T x) := by
    funext j i
    exact map_mul (StalkRing.global X.R x) _ _
  rw [matrixIdeal,row_class,e]
  rfl
end Oka.Grauert.AnalyticSpace.RelativeFlatness
