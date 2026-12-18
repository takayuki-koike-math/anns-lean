module

public import Oka.FlatRowValues

/-! Both relevant stalk constructions respect addition and finite powers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}

theorem morph_plus (p : Y) {K H : SheafOfModules.{0} S} (a b : K ⟶ H) (v : G c K p) :
    morph c p (a+b) v = morph c p a v + morph c p b v := by
  obtain ⟨U,_,hu,s,rfl⟩ := ComplexStalk.repr v (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,morph_germ,morph_germ,← at_add]
  rfl

def fibreValues (x : X) : Values R where
  space M := G d M x
  map a := morph d x a
  identity := ComplexStalk.id d
  comp := fun a b y => ComplexStalk.comp d a b y
  add := fun a b y => morph_plus d x a b y

variable (Ω l p)
theorem push_identity (n : ℕ) (v : G c (term u Ω l M n) p) :
    push u c Ω l p (𝟙 M) n v = v := by
  have h : CoverComplex.component u.σ Ω l (𝟙 M) n = 𝟙 _ := by
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ i => rfl
  rw [push,h,ComplexStalk.id]

theorem push_add (a b : M ⟶ N) (n : ℕ) (v : G c (term u Ω l M n) p) :
    push u c Ω l p (a+b) n v = push u c Ω l p a n v + push u c Ω l p b n v := by
  have h : CoverComplex.component u.σ Ω l (a+b) n =
      CoverComplex.component u.σ Ω l a n + CoverComplex.component u.σ Ω l b n := by
    cases n with
    | zero => exact (isZero_zero _).eq_of_src _ _
    | succ i => rfl
  rw [push,h,morph_plus]

def termValues (n : ℕ) : Values R where
  space M := G c (term u Ω l M n) p
  map a := push u c Ω l p a n
  identity := push_identity u Ω l p c n
  comp := fun a b y => (push_comp u c Ω l p a b n y).symm
  add := fun a b y => push_add u Ω l p c a b n y
end Oka.Grauert.Perfect
