module

public import Oka.ProductAtlas
public import Oka.FibreAnalytic

/-! Local separation by finitely many coordinates, analytic equalizers and diagonals. -/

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
variable {f j : TopCat.of X ⟶ TopCat.of Y} {p : Y} {x y : X}


theorem distinguish (a : Atlas A) (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (I : Type) (_ : Fintype I)
      (t : I → Coeff A.R U), ∀ y z : U, (∀ i, A.ev y (t i) = A.ev z (t i)) → y = z := by
  obtain ⟨U,_,hu,h⟩ := a x ⊤ trivial
  obtain ⟨I,fI,s,D,hd,hs⟩ := IsStein.coordinates h ⟨x,hu⟩
  let j : up U D ≤ up U ⊤ := up_mono U le_top
  refine ⟨up U D,(up_mem U ⟨x,hu⟩).mpr hd,I,fI,fun i => ρ A.R j (s i),?_⟩
  intro y z e
  let Y : U := ⟨y.val,up_le U y.property⟩
  let Z : U := ⟨z.val,up_le U z.property⟩
  have d : Y = Z := hs.inj ((up_mem U Y).mp y.property) ((up_mem U Z).mp z.property)
    (funext fun i => (A.res j y (s i)).symm.trans ((e i).trans (A.res j z (s i))))
  exact Subtype.ext (congrArg (fun q : U => q.val) d)

theorem equalizer [T2Space Y] (g : Map A B f) (h : Map A B j) (b : Atlas B) :
    AnalyticSubset A {x | f x = j x} := by
  apply analytic_iff_equations.mpr
  intro x
  by_cases he : f x = j x
  · obtain ⟨D,hd,I,fI,t,ht⟩ := distinguish b (f x)
    let U := pre f D ⊓ pre j D
    let l : U ≤ pre f D := inf_le_left
    let r : U ≤ pre j D := inf_le_right
    refine ⟨U,⟨hd,show j x ∈ D by rwa [← he]⟩,I,fI,fun i =>
      ρ A.R l (pull g.ringMap D (t i)) - ρ A.R r (pull h.ringMap D (t i)),fun y => ?_⟩
    simp only [map_sub,A.res,g.ev,h.ev,sub_eq_zero,mem_ofPred_eq]
    exact ⟨fun e i => congrArg (fun w : D => B.ev w (t i)) (Subtype.ext e),
      fun e => congrArg Subtype.val (ht ⟨f y,y.property.1⟩ ⟨j y,y.property.2⟩ e)⟩
  apply (EquationsAt.empty A x).congr
  have H : ∀ᶠ y in 𝓝 x, f y ≠ j y :=
    (isOpen_ne_fun f.hom.continuous j.hom.continuous).mem_nhds he
  exact H.mono fun _ h => iff_of_false id h

theorem diagonal [T2Space X] (a : Atlas A) :
    AnalyticSubset (product a a) (Set.diagonal X) :=
  equalizer (fstMap a a) (sndMap a a) a
end Oka.Grauert.Cartesian
