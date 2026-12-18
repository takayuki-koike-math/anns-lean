module

public import Oka.FiniteCoverSupport

/-! Multiplication on the source acts on each term by the corresponding germ of the base parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (Ω : I → Opens X) (l : List I) (p : Y)

theorem scalar_component (z : Coeff S ⊤) (n : ℕ) :
    CoverComplex.component u.σ Ω l (times T M (pull u.σ ⊤ z)) n =
      times D (term u Ω l M n) z := by
  cases n with
  | zero => exact (isZero_zero (SheafOfModules.{0} S)).eq_of_src _ _
  | succ n =>
    ext V s
    funext t
    change Co M Ω (pre f V.unop) l (n+1) at s
    let H := area Ω (pre f V.unop) t
    change ρ R (le_top (a := H)) (pull u.σ ⊤ z) • s t =
      ρ R (area_le (Ω := Ω) (U := pre f V.unop) t) (pull u.σ V.unop (ρ S le_top z)) • s t
    rw [← pull_res,Transfer.rr]
    rfl

theorem scalar_push (z : Coeff S ⊤) (n : ℕ) (x : G c (term u Ω l M n) p) :
    push u c Ω l p (times T M (pull u.σ ⊤ z)) n x =
      StalkModule.act (StalkRing.global S p z) x := by
  rw [push,scalar_component,global_act]
  rfl

variable {Ω l}
theorem GoodCover.factor [T2Space Y] [LocallyCompactSpace Y]
    (r : GoodCover R B f Ω l) (b : Atlas B) (d : ℂ →+* Coeff R ⊤)
    (hf : ProperSupport f M) (hM : Coherent R M) {z : Coeff S ⊤}
    (h : ∀ x, f x = p → Function.Injective (scale T d M x (pull u.σ ⊤ z))) (j : ℕ) :
    Function.Bijective (push u c Ω l p (Principal.onto T M (pull u.σ ⊤ z)) j) := by
  let e := Principal.onto T M (pull u.σ ⊤ z)
  have hk := kernel_coherent e hM (Principal.coherent T M _ hM)
  apply r.bijective u c p b e hk (hf.mono (Principal.support_kernel e))
  apply RegularSequence.kernel_away (f := f) p e d hk.1
  intro x hx v w hv
  apply h x hx
  change morph d x (times T M (pull u.σ ⊤ z)) v = morph d x (times T M (pull u.σ ⊤ z)) w
  rw [← Principal.onto_inc,ComplexStalk.comp,ComplexStalk.comp]
  exact congrArg _ hv
end Oka.Grauert.Perfect
