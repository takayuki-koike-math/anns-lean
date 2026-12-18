module

public import Oka.FiniteCoverLeray

/-! The coefficient maps on Čech cochains and exactness on every stalk, including the initial zero term. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech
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

abbrev term (M : SheafOfModules.{0} R) (n : ℕ) := (complex u M Ω l).X n

abbrev terms (M : SheafOfModules.{0} R) :=
  cochains D c (complex u M Ω l) p

abbrev push (a : M ⟶ N) (n : ℕ) :=
  morph c p (CoverComplex.component u.σ Ω l a n)

def cochainMap (a : M ⟶ N) :
    let _ := StalkRing.ring D p
    Arrow (terms u c Ω l p M) (terms u c Ω l p N) := by
  let _ := StalkRing.ring D p
  refine ⟨fun j => FormalComparison.linear c p (CoverComplex.component u.σ Ω l a j),?_⟩
  intro j x
  have h : (complex u M Ω l).d j ≫ CoverComplex.component u.σ Ω l a (j+1) =
      CoverComplex.component u.σ Ω l a j ≫ (complex u N Ω l).d j := by
    cases j with
    | zero => exact (zero_comp).trans comp_zero.symm
    | succ j =>
      ext V s
      exact (δ_act (l := l) (Ω := Ω) (U := pre f V.unop) (n := j+1) a s).symm
  exact (ComplexStalk.comp c _ _ x).symm.trans ((congrArg
    (fun e => morph c p e x) h).trans (ComplexStalk.comp c _ _ x))

theorem push_comp {L : SheafOfModules.{0} R} (a : M ⟶ N) (b : N ⟶ L)
    (j : ℕ) (x : G c (term u Ω l M j) p) :
    push u c Ω l p b j (push u c Ω l p a j x) = push u c Ω l p (a ≫ b) j x := by
  have h : CoverComplex.component u.σ Ω l (a ≫ b) j =
      CoverComplex.component u.σ Ω l a j ≫ CoverComplex.component u.σ Ω l b j := by
    cases j with
    | zero => exact zero_comp.symm
    | succ j => rfl
  unfold push
  rw [h,ComplexStalk.comp]

variable {Ω l}
theorem GoodCover.short (r : GoodCover R B f Ω l) (b : Atlas B)
    {Z : ShortComplex (SheafOfModules.{0} R)} (e : Z.ShortExact) (h : Coherent R Z.X₁)
    (n : ℕ) : ShortLinear (push u c Ω l p Z.f n) (push u c Ω l p Z.g n) := by
  have hs : (CoverComplex.sequence u.σ Ω l Z).ShortExact := by
    apply CoverComplex.shortExact _ e
    intro V y hy
    obtain ⟨W,i,hw,hv⟩ := b y V hy
    exact ⟨W,i,hw,r h hv⟩
  exact ComplexStalk.short c p
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hs n)
end Oka.Grauert.Perfect
