module

public import Oka.ThickComplex

/-! Restriction of scalars from the reduction commutes with the local Čech complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Reduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Layers Cech CoverComplex
variable {M : SheafOfModules.{0} A.R}

variable (T) in
def asReduced (x : Co ((Layers.forget T).obj M) Ω U l n) : Co M Ω U l n := fun t => x t

theorem delta_reduced {x : Co ((Layers.forget T).obj M) Ω U l n} : δ (asReduced T x) = asReduced T (δ x) := by
  induction l generalizing U n with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair_ext
      · exact ih (x := aug Ω l (x .nil))
      · rfl
    | succ n =>
      apply pair_ext
      · exact ih (x := fst x)
      · change res le_rfl inf_le_left (asReduced T (fst x)) - δ (asReduced T (snd x)) = _
        rw [ih]
        rfl

variable (u : Lift T D g)
include u in
theorem mul_reduced (s : Coeff S P) (x : Co ((Layers.forget T).obj M) Ω (pre f P) l n) :
    asReduced T (mul (pull u.σ P s) x) =
      mul (pull (bottom D g) P s) (asReduced T x) := by
  funext j
  let i := area_le (Ω := Ω) (U := pre f P) j
  have e : ρ A.R i (pull (bottom D g) P s) = T.map _ (ρ R i (pull u.σ P s)) :=
    (congrArg (ρ A.R i) (u.square P s).symm).trans (T.map_res i _).symm
  change _ = ρ A.R i (pull (bottom D g) P s) • asReduced T x j
  rw [e]
  rfl

variable (M : SheafOfModules.{0} A.R) (Ω : I → Opens X) (l : List I)

def coIso (n : ℕ) :
    sheaf u.σ ((Layers.forget T).obj M) Ω l n ≅ sheaf (bottom D g) M Ω l n where
  hom := { val := {
    app := fun V => ModuleCat.ofHom (X := object u.σ ((Layers.forget T).obj M) Ω l n V.unop)
      (Y := object (bottom D g) M Ω l n V.unop)
      { toFun := asReduced T
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => mul_reduced u a x }
    naturality := by intros; rfl } }
  inv := { val := {
    app := fun V => ModuleCat.ofHom (X := object (bottom D g) M Ω l n V.unop)
      (Y := object u.σ ((Layers.forget T).obj M) Ω l n V.unop)
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => (mul_reduced (Ω := Ω) (l := l) (n := n)
          (M := M) (P := V.unop) u a x).symm }
    naturality := by intros; rfl } }
  hom_inv_id := by ext V x; rfl
  inv_hom_id := by ext V x; rfl

def itemIso : ∀ n, item u.σ ((Layers.forget T).obj M) Ω l n ≅ item (bottom D g) M Ω l n
  | 0 => Iso.refl _
  | n+1 => coIso u M Ω l (n+1)

theorem itemComm (n : ℕ) :
    (itemIso u M Ω l n).hom ≫ CoverComplex.d (bottom D g) M Ω l n =
      CoverComplex.d u.σ ((Layers.forget T).obj M) Ω l n ≫ (itemIso u M Ω l (n+1)).hom := by
  cases n with
  | zero => simp [CoverComplex.d]
  | succ n =>
    ext V x
    exact delta_reduced (x := (show Co ((Layers.forget T).obj M) Ω (pre f V.unop) l (n+1) from x))

def reducedIso (q : ℕ) :
    CoverComplex.H u.σ ((Layers.forget T).obj M) Ω l q ≅
      CoverComplex.H (bottom D g) M Ω l q := by
  let e : ShortComplex.mk _ _ (sq u.σ ((Layers.forget T).obj M) Ω l q) ≅
      ShortComplex.mk _ _ (sq (bottom D g) M Ω l q) :=
    ShortComplex.isoMk (itemIso u M Ω l q) (itemIso u M Ω l (q+1))
      (itemIso u M Ω l (q+2)) (itemComm u M Ω l q) (itemComm u M Ω l (q+1))
  exact rowIso _ _ _ _ q ≪≫ ShortComplex.homologyMapIso e ≪≫ (rowIso _ _ _ _ q).symm


end Oka.Grauert.Reduction
