module

public import Oka.AnalyticSpaceSplitSpace
public import Oka.SplitExtensionArrow

/-! Functoriality of split extensions over varying analytic spaces. The relative summand is contravariant in modules. -/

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

variable (f : X ⟶ Y) (u : N ⟶ push f.lift.σ M)

def map (m : Coherent X.R M) (n : Coherent Y.R N) (f : X ⟶ Y)
    (u : N ⟶ push f.lift.σ M) : space m ⟶ space n :=
  ⟨f.base,f.hol,arrow f.lift u m.1 n.1,arrow_linear f.lift u m.1 n.1 f.linear⟩

theorem map_base (x : X) : (map m n f u).base x = f.base x := rfl

theorem map_sections {U : Opens Y} (s : Pair Y.T N U) :
    pull (map m n f u).lift.σ U s = mapPair f.lift u U s := rfl

@[reassoc] theorem map_proj : map m n f u ≫ proj n = proj m ≫ f := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  refine (map_incl f.lift u s).trans ?_
  exact (ρ_id (pull (proj m ≫ f).lift.σ U s)).symm

@[reassoc] theorem zero_map : zero m ≫ map m n f u = f ≫ zero n := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id _).symm

theorem map_id : map m m (𝟙 X) (𝟙 M) = 𝟙 _ := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id _).symm

theorem map_comp {L : SheafOfModules.{0} Z.R} (l : Coherent Z.R L)
    (g : Y ⟶ Z) (v : L ⟶ push g.lift.σ N) :
    map m n f u ≫ map n l g v = map m l (f ≫ g) (v ≫ (direct g.lift.σ).map u) := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id _).symm
end Split
end Oka.Grauert.AnalyticSpace
