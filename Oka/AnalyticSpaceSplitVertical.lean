module

public import Oka.AnalyticSpaceSplitStein
public import Oka.CechColumns
public import Oka.CoherentMaps

/-! Contravariant maps of split extensions over a fixed base and their effect on sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {X : AnalyticSpace}
variable {M N L : SheafOfModules.{0} X.R}
variable (m : Coherent X.R M) (n : Coherent X.R N) (l : Coherent X.R L)
variable (u : M ⟶ N) (v : N ⟶ L)

abbrev vertical (m : Coherent X.R M) (n : Coherent X.R N) (u : M ⟶ N) :
    space n ⟶ space m := map n m (𝟙 X) u

theorem vertical_identity : vertical m m (𝟙 M) = 𝟙 _ := map_id m

theorem vertical_comp : vertical n l v ≫ vertical m n u = vertical m l (u ≫ v) := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id _).symm

theorem vertical_nil {U : Opens X} (s : Sec M U) :
    pull (vertical m n u).lift.σ U (nil X.T M U s) = nil X.T N U (action u U s) :=
  map_nil (Hom.lift (𝟙 X)) u s

theorem vertical_injective : Function.Injective (vertical m n) := by
  intro a b e
  ext U s
  let t : Sec M U.unop := s
  have d := pull_of_eq e U.unop (show U.unop ≤ U.unop from le_rfl) (nil X.T M U.unop t)
  have w := (vertical_nil m n a t).symm.trans (d.trans
    ((ρ_id (pull (vertical m n b).lift.σ U.unop (nil X.T M U.unop t))).trans
      (vertical_nil m n b t)))
  exact congrArg (fun z : Pair X.T N U.unop => z.snd) w

theorem vertical_epi_of_mono [Mono u] : Epi (vertical m n u) := by
  apply epi_of_injective (vertical m n u) (fun x => ⟨x,rfl⟩)
  intro U s t e
  refine Pair.ext (T := X.T) (M := M)
    (congrArg (fun w : Pair X.T N U => w.fst) e) ?_
  exact Cech.inj (b := u) inferInstance U (congrArg (fun w : Pair X.T N U => w.snd) e)

theorem vertical_closed_of_epi [Epi u] : ClosedImmersion (vertical m n u) where
  closed := Topology.IsClosedEmbedding.id
  onto x t := by
    obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr t (show x ∈ (⊤ : Opens X) from trivial)
    let a : Pair X.T N U := s
    obtain ⟨V,i,hv,b,d⟩ := epi_lifts u inferInstance U a.snd x h
    let y := make X.T M (ρ X.R i a.fst) b
    refine ⟨StalkRing.germ (space m).R hv y,?_⟩
    refine (pullAt_germ (vertical m n u).lift x hv y).trans ?_
    exact (congrArg (StalkRing.germ (space n).R hv)
      (show pull (vertical m n u).lift.σ V y = ρ (space n).R i s from
        Pair.ext (T := X.T) (M := N) rfl d)).trans (StalkRing.restrict (space n).R i hv s)
end Split
end Oka.Grauert.AnalyticSpace
