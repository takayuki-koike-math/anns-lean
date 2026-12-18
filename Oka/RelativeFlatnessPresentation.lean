module

public import Oka.RelativeFlatnessSpan

/-! A local matrix presentation by two global tuples on a Stein space. -/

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

abbrev relationsOf (s : I → Sec M ⊤) := kernel (Presentation.project s)
abbrev relMap (s : I → Sec M ⊤) := kernel.ι (Presentation.project s)

theorem relations_coherent (m : Coherent X.R M) (s : I → Sec M ⊤) :
    Coherent X.R (relationsOf s) :=
  Presentation.relations s m X.coherent

theorem stalk_sequence (s : I → Sec M ⊤) (x : X) :
    Function.Injective (linearStalk (relMap s) x) ∧
      Function.Exact (linearStalk (relMap s) x) (linearStalk (Presentation.project s) x) :=
  ⟨ComplexStalk.injective X.scalars _ x,
    ComplexStalk.exact X.scalars x (ShortComplex.exact_kernel _)⟩

def tupleMap (s : I → Sec M ⊤) (x : X) :
    (I → X.LocalRing x) →ₗ[X.LocalRing x] G X.scalars M x :=
  (linearStalk (Presentation.project s) x).comp (tupleEquiv X I x).symm.toLinearMap

omit [Fintype J] in
def rowMap (s : I → Sec M ⊤) (t : J → Sec (relationsOf s) ⊤) :
    J → I → Coeff X.R ⊤ :=
  fun j => action (relMap s) ⊤ (t j)

theorem kernel_span (s : I → Sec M ⊤) (t : J → Sec (relationsOf s) ⊤)
    (h : Function.Surjective (linearStalk (Presentation.project t) x)) :
    (linearStalk (Presentation.project s) x).ker =
      Submodule.span (X.LocalRing x)
        (Set.range (fun j => atGerm (action (relMap s) ⊤ (t j)) x)) := by
  rw [← LinearMap.range_eq_top,projection_range] at h
  rw [(stalk_sequence s x).2.linearMap_ker_eq,← Submodule.map_top,← h,Submodule.map_span,
    ← Set.range_comp]
  apply congrArg (Submodule.span (X.LocalRing x))
  apply congrArg Set.range
  funext j
  exact ComplexStalk.morph_germ X.scalars (relMap s) trivial (t j)
end Oka.Grauert.AnalyticSpace.RelativeFlatness
