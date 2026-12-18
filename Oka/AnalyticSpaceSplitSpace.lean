module

public import Oka.AnalyticSpaceValues
public import Oka.AnalyticSpaceImmersion
public import Oka.SplitExtensionPresented
public import Oka.SplitExtensionCoherent

/-! The analytic space with structure sheaf O ⊕ M for any coherent module M, with its finite projection and closed zero section. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {M M' : SheafOfModules.{0} X.R} {N N' : SheafOfModules.{0} Y.R}
variable (m : Coherent X.R M) (m' : Coherent X.R M') (n : Coherent Y.R N) (n' : Coherent Y.R N')

abbrev space (m : Coherent X.R M) : AnalyticSpace where
  carrier := X
  A := X.A
  atlas := X.atlas
  R := sheaf X.T M
  T := thickening X.T M m.1
  scalars := SplitExtension.scalars X.T M X.scalars
  presented := SplitExtension.presented X.T M m.1 X.presented
  coherent := SplitExtension.coherent X.T M X.coherent m

def proj (m : Coherent X.R M) : space m ⟶ X :=
  ⟨𝟙 _,Grauert.Map.id _,SplitExtension.projection X.T M m.1,projection_preserves X.T M m.1 _⟩

def zero (m : Coherent X.R M) : X ⟶ space m :=
  ⟨𝟙 _,Grauert.Map.id _,zeroSection X.T M m.1,zero_preserves X.T M m.1 _⟩

@[simp] theorem zero_proj : zero m ≫ proj m = 𝟙 X := by
  refine Hom.section_ext (f := zero m ≫ proj m) (g := 𝟙 X) (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id s).symm

theorem closed : ClosedImmersion (zero m) := by
  refine ⟨Topology.IsClosedEmbedding.id,fun x s => ⟨(proj m).stalkMap x s,?_⟩⟩
  refine (comp_stalk (zero m) (proj m) x s).symm.trans ?_
  exact (DFunLike.congr_fun (at_equal (zero_proj m) x rfl rfl) s).trans (identity_at x s)

theorem proper : IsProperMap (proj m).base := isProperMap_id

theorem finite (x : X) : (Fiber (proj m).base x).Finite := finite_singleton x

theorem structure_split :
    Coherent X.R (push (proj m).lift.σ (SheafOfModules.unit (space m).R)) :=
  algebra_coherent X.T M X.coherent m
end Split
end Oka.Grauert.AnalyticSpace
