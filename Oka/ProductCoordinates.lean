module

public import Oka.AnalyticAtlas

/-! Coordinate germs in which every section of an analytic space is the restriction of a holomorphic germ. -/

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


structure Test (A : Functions X) (x : X) (s : X → I → ℂ) : Prop where
  cont : ContinuousAt s x
  rep : ∀ {U : Opens X} (_ : x ∈ U) (a : Coeff A.R U),
    ∃ g : (I → ℂ) → ℂ, AnalyticAt ℂ g (s x) ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, A.ev ⟨y,hy⟩ a = g (s y)

def extend (U : Opens X) (s : U → I → ℂ) (x : X) : I → ℂ :=
  if h : x ∈ U then s ⟨x,h⟩ else 0

omit [Fintype I] in
theorem extend_on (s : U → I → ℂ) (x : U) : extend U s x.val = s x :=
  dite_eq_left x.property

theorem test_on_open (s : I → (onOpen A U).Global) (x : U)
    (h : (onOpen A U).Represents s x) :
    Test A x.val (extend U ((onOpen A U).tuple s)) := by
  constructor
  · unfold ContinuousAt
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x,extend_on]
    apply (tendsto_map'_iff).mpr
    simpa only [Function.comp_def,extend_on] using ((onOpen A U).tuple_cont s).tendsto x
  · intro D hd a
    let i : up U (down U D) ≤ D := by rintro _ ⟨z,hz,rfl⟩; exact hz
    obtain ⟨g,hg,he⟩ := h (down U D) hd (ρ A.R i a)
    refine ⟨g,by rw [extend_on]; exact hg,?_⟩
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x,Filter.eventually_map]
    filter_upwards [he] with y hy hD
    rw [extend_on]
    exact (A.res i ⟨y.val,(up_mem U y).mpr (show y ∈ down U D from hD)⟩ a).symm.trans (hy hD)

theorem exists_test (a : Atlas A) (x : X) :
    ∃ (I : Type) (_ : Fintype I) (s : X → I → ℂ), Test A x s := by
  obtain ⟨U,_,hu,h⟩ := a x ⊤ trivial
  let z : U := ⟨x,hu⟩
  obtain ⟨I,fI,s,V,hv,hs⟩ := IsStein.coordinates h z
  exact ⟨I,fI,_,test_on_open s z (hs.repr z hv)⟩

end Oka.Grauert.Cartesian
