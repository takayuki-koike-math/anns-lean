module

public import Oka.SteinFiniteGenerators

/-! Coordinates on a finite cover using global generators of the direct image. -/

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

variable {J : Type} [Fintype J] {t : J → B.Global} {s : I → A.Global}

def pullGlobal (g : Map A B f) (b : B.Global) : A.Global :=
  ρ A.R (show (⊤ : Opens X) ≤ pre f ⊤ from fun _ _ => trivial) (pull g.ringMap ⊤ b)

theorem val_pull (g : Map A B f) (b : B.Global) (x : X) :
    A.val (pullGlobal g b) x = B.val b (f x) :=
  (A.res (show (⊤ : Opens X) ≤ pre f ⊤ from fun _ _ => trivial) ⟨x,trivial⟩ _).trans (g.ev b _)

theorem represents [T1Space X] [NormalSpace X] (g : Map A B f) (h : FiniteOver f)
    (hs : Generates A B f V (cutTuple A (pre f V) s))
    (x : pre f V) (ht : B.Represents t (f x)) :
    A.Represents (Sum.elim s (pullGlobal g ∘ t)) x.val := by
  intro U hx w
  obtain ⟨D,i,hd,a,ha⟩ := hs.rep h w x hx
  choose l hl el using fun j => ht D hd (a j)
  let T := Sum.elim s (pullGlobal g ∘ t)
  let P := project (Sum.inr : J → I ⊕ J)
  have e (y : X) : P (A.tuple T y) = B.tuple t (f y) :=
    funext fun j => val_pull g (t j) y
  let F (z : I ⊕ J → ℂ) := ∑ j, l j (P z) * z (.inl j)
  refine ⟨F,Finset.analyticAt_fun_sum _ (fun j _ => ?_),?_⟩
  · exact ((hl j).comp_of_eq (P.analyticAt _) (e x)).mul
      ((ContinuousLinearMap.proj (Sum.inl j) : (I ⊕ J → ℂ) →L[ℂ] ℂ).analyticAt _)
  · filter_upwards [ha,(pre f D).isOpen.mem_nhds (show x.val ∈ pre f D from hd),
      (f.hom.continuous.tendsto x.val).eventually (eventually_all.mpr el)] with y hy he h' hU
    refine (hy hU (i he) he).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg₂ (· * ·) ((h' j he).trans (congrArg (l j) (e y).symm))
      (A.res le_top ⟨y,show y ∈ pre f V from i he⟩ (s j))
end Oka.Grauert.SteinFactor
