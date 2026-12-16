module

public import Oka.ProductProjections

/-! Holomorphic functional calculus on each open subset of the product. -/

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


theorem calculus_section (s : K → Coeff (product a b).R W) (g : (K → ℂ) → ℂ)
    (h : ∀ x : W, AnalyticAt ℂ g (fun k => (product a b).ev x (s k))) :
    ∃ t : Coeff (product a b).R W, ∀ x : W,
      (product a b).ev x t = g (fun k => (product a b).ev x (s k)) := by
  apply as_section a b
  intro x I J fI fJ l r hl hr
  choose v hv he using fun k => regular a b (s k) x hl hr
  let u := fun z => fun k => v k z
  have e : u (pair l r x) = fun k => (product a b).ev x (s k) :=
    funext fun k => ((he k).self_of_nhds x.property).symm
  refine ⟨g ∘ u,(h x).comp_of_eq (AnalyticAt.pi hv) e,?_⟩
  filter_upwards [eventually_all.mpr he] with y hy hW
  exact congrArg g (funext fun k => hy k hW)

theorem calculus (W : Opens (X × Y)) : (onOpen (product a b) W).Calculus := by
  intro K fK s U g h
  let i : up W U ≤ up W ⊤ := up_mono W le_top
  let v := fun k => ρ (product a b).R i (s k)
  have hv (x : U) : (fun k => (product a b).ev
      (⟨x.val.val,(up_mem W x.val).mpr x.property⟩ : up W U) (v k)) =
      (onOpen (product a b) W).tuple s x.val :=
    funext fun k => (product a b).res i _ _
  have hs (x : up W U) : AnalyticAt ℂ g (fun k => (product a b).ev x (v k)) := by
    obtain ⟨_,y,hy,rfl⟩ := x
    exact (hv (⟨y,hy⟩ : U)).symm ▸ h y hy
  obtain ⟨t,ht⟩ := calculus_section a b v g hs
  exact ⟨t,fun x => (ht ⟨x.val.val,(up_mem W x.val).mpr x.property⟩).trans (congrArg g (hv x))⟩

end Oka.Grauert.Cartesian
