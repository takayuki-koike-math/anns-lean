module

public import Oka.SteinFactorLiftCoordinates

/-! On an analytic space a global tuple that represents every germ at a point is already a local coordinate system there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
open Stein.Open
variable {J : Type} [Fintype J] {x : X}
variable {s : I → A.Global} {t : J → A.Global}


theorem coordinates_of_rep (a : Atlas A) (h : A.Represents t x) :
    ∃ U : Opens X, x ∈ U ∧ A.Coordinates t U := by
  obtain ⟨P,_,hp,hP⟩ := a x ⊤ trivial
  let y : P := ⟨x,hp⟩
  let B := onOpen A P
  let r := restrict A P t
  obtain ⟨I,fi,s,U,hu,hs⟩ := IsStein.coordinates hP y
  choose g hg eg using fun i => h (up P ⊤) (up_top P hp) (s i)
  let G := fun z i => g i z
  have H : AnalyticAt ℂ G (B.tuple r y) := by
    unfold B r
    rw [restrict_tuple]
    exact AnalyticAt.pi hg
  have e : ∀ᶠ w in 𝓝 y, w ∈ U ∧ AnalyticAt ℂ G (B.tuple r w) ∧
      G (B.tuple r w) = B.tuple s w := by
    filter_upwards [U.isOpen.mem_nhds hu,
      ((B.tuple_cont r).tendsto y).eventually H.eventually_analyticAt,
      (continuous_subtypeVal.tendsto y).eventually (eventually_all.mpr eg)] with w hw hG he
    refine ⟨hw,hG,?_⟩
    unfold B r
    rw [restrict_tuple]
    exact funext fun i => (he i (up_top P w.property)).symm
  obtain ⟨V,hv,ho,hy⟩ := mem_nhds_iff.mp e
  let D : Opens P := ⟨V,ho⟩
  have i : D ≤ U := fun _ h => (hv h).1
  exact ⟨up P D,(up_mem P y).mpr hy,lift_coordinates
    (change_coordinates (hs.restrict i) G (fun _ h => (hv h).2.1) (fun _ h => (hv h).2.2))⟩

theorem global_calculus (a : Atlas A) : A.Calculus := by
  intro I fi s U g hg
  apply Cartesian.by_tests a
  intro x J fj u hu
  choose v hv ev using fun i => hu.rep (U := ⊤) trivial (s i)
  let H := fun z i => v i z
  have e : ∀ᶠ y in 𝓝 x.val, A.tuple s y = H (u y) :=
    (eventually_all.mpr ev).mono fun _ h => funext fun i => h i trivial
  exact ⟨g ∘ H,(hg x x.property).comp_of_eq (AnalyticAt.pi hv) e.self_of_nhds.symm,
    e.mono fun _ h _ => congrArg g h⟩
end Oka.Grauert.SteinFactor
