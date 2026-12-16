module

public import Oka.ProductSheaf
public import Oka.HolomorphicDirect
public import Oka.ClosedComposition

/-! The two projections of the product are holomorphic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable (a : Atlas A) (b : Atlas B)


abbrev left (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of (X × Y) ⟶ TopCat.of X := TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

abbrev right (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of (X × Y) ⟶ TopCat.of Y := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

theorem as_section {f : W → ℂ} (h : Regular A B f) :
    ∃ s : Coeff (product a b).R W, ∀ x : W, (product a b).ev x s = f x :=
  ⟨(⟨f,h⟩ : functions A B W),fun _ => rfl⟩

def fstMap : Map (product a b) A (left X Y) := by
  apply Map.ofPull
  intro U t
  let W := pre (left X Y) U
  let f := fun y : W => A.ev ⟨y.val.1,y.property⟩ t
  apply as_section a b (f := f)
  intro x I J fI fJ l r hl hr
  obtain ⟨g,hg,he⟩ := hl.rep x.property t
  refine ⟨g ∘ Prod.fst,hg.comp_of_eq (analyticAt_fst (p := pair l r x)) rfl,?_⟩
  filter_upwards [(continuous_fst.tendsto x.val).eventually he] with y hy hw
  exact hy hw

def sndMap : Map (product a b) B (right X Y) := by
  apply Map.ofPull
  intro V t
  let W := pre (right X Y) V
  let f := fun y : W => B.ev ⟨y.val.2,y.property⟩ t
  apply as_section a b (f := f)
  intro x I J fI fJ l r hl hr
  obtain ⟨g,hg,he⟩ := hr.rep x.property t
  refine ⟨g ∘ Prod.snd,hg.comp_of_eq (analyticAt_snd (p := pair l r x)) rfl,?_⟩
  filter_upwards [(continuous_snd.tendsto x.val).eventually he] with y hy hw
  exact hy hw

end Oka.Grauert.Cartesian
