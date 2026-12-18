module

public import Oka.RelativeFlatnessPresentation

/-! Computing the intrinsic projectivity ideal from relations at a stalk. -/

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
def values (X : AnalyticSpace) (T : J → I → Coeff X.R ⊤) (x : X) : J → I → X.LocalRing x :=
  fun j i => StalkRing.global X.R x (T j i)

theorem tuple_kernel (s : I → Sec M ⊤) (t : J → Sec (relationsOf s) ⊤)
    (h : Function.Surjective (linearStalk (Presentation.project t) x)) :
    (tupleMap s x).ker =
      Submodule.span (X.LocalRing x) (Set.range (values X (rowMap s t) x)) := by
  rw [tupleMap,LinearMap.ker_comp,← Submodule.map_equiv_eq_comap_symm,
    kernel_span s t h,Submodule.map_span,← Set.range_comp]
  apply congrArg (Submodule.span (X.LocalRing x))
  apply congrArg Set.range
  funext j
  exact coords_global x (action (relMap s) ⊤ (t j))

def obstructionIdeal (M : SheafOfModules.{0} X.R) : IdealFamily.Ideals X.R :=
  fun x => projectiveIdeal (X.LocalRing x) (G X.scalars M x)

theorem obstruction_matrix (s : I → Sec M ⊤) (t : J → Sec (relationsOf s) ⊤)
    (u : Function.Surjective (linearStalk (Presentation.project s) x))
    (h : Function.Surjective (linearStalk (Presentation.project t) x))
    (r : X.LocalRing x) :
    r ∈ obstructionIdeal M x ↔
      r • vector (values X (rowMap s t) x) ∈ Submodule.span (X.LocalRing x)
        (Set.range (Depth.columns (values X (rowMap s t) x))) :=
  projective_matrix _ (tuple_kernel s t h) (u.comp (tupleEquiv X I x).symm.surjective) r
end Oka.Grauert.AnalyticSpace.RelativeFlatness
