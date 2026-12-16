module

public import Oka.ThickMap

/-! Comparison of the complex of a nilpotent layer with the complex on the reduced spaces, including the action of the full base ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Cech CoverComplex
variable (u : Lift T D g) (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I)


def coIso (n : ℕ) :
    sheaf u.σ (T.quotient M) Ω l n ≅ sheaf (bottom D g) (T.graded M) Ω l n where
  hom := { val := {
    app := fun V => ModuleCat.ofHom (X := object u.σ (T.quotient M) Ω l n V.unop)
      (Y := object (bottom D g) (T.graded M) Ω l n V.unop)
      { toFun := asGraded T
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => mul_co u a x }
    naturality := by intros; rfl } }
  inv := { val := {
    app := fun V => ModuleCat.ofHom (X := object (bottom D g) (T.graded M) Ω l n V.unop)
      (Y := object u.σ (T.quotient M) Ω l n V.unop)
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => (mul_co (Ω := Ω) (l := l) (n := n)
          (M := M) (P := V.unop) u a x).symm }
    naturality := by intros; rfl } }
  hom_inv_id := by ext V x; rfl
  inv_hom_id := by ext V x; rfl

def itemIso : ∀ n, item u.σ (T.quotient M) Ω l n ≅ item (bottom D g) (T.graded M) Ω l n
  | 0 => Iso.refl _
  | n+1 => coIso u M Ω l (n+1)

theorem itemComm (n : ℕ) :
    (itemIso u M Ω l n).hom ≫ CoverComplex.d (bottom D g) (T.graded M) Ω l n =
      CoverComplex.d u.σ (T.quotient M) Ω l n ≫ (itemIso u M Ω l (n+1)).hom := by
  cases n with
  | zero => simp [CoverComplex.d]
  | succ n =>
    ext V x
    exact delta (x := (show Co (T.quotient M) Ω (pre f V.unop) l (n+1) from x))

def layerIso (q : ℕ) :
    CoverComplex.H u.σ (T.quotient M) Ω l q ≅
      CoverComplex.H (bottom D g) (T.graded M) Ω l q := by
  let e : ShortComplex.mk _ _ (sq u.σ (T.quotient M) Ω l q) ≅
      ShortComplex.mk _ _ (sq (bottom D g) (T.graded M) Ω l q) :=
    ShortComplex.isoMk (itemIso u M Ω l q) (itemIso u M Ω l (q+1))
      (itemIso u M Ω l (q+2)) (itemComm u M Ω l q) (itemComm u M Ω l (q+1))
  exact rowIso _ _ _ _ q ≪≫ ShortComplex.homologyMapIso e ≪≫ (rowIso _ _ _ _ q).symm

variable [T2Space Y]
open Locality Stein.Open
def onBase (q : ℕ) (basis : Tests P) (cover : pre f P ≤ l.toFinset.sup Ω)
    (ha : ∀ {W : Opens Y}, W ≤ P → basis.good W → Leray (T.graded M) Ω (pre f W) l) :
    restrict P (CoverComplex.H u.σ (T.quotient M) Ω l q) ≅
      restrict P ((forget D).obj (imageModule g q (T.graded M))) :=
  (resF P S).mapIso (layerIso u M Ω l q) ≪≫
    CoverComplex.compare _ _ q basis cover ha ≪≫
    (resF P S).mapIso (derivedBottom D g _ q).symm

end Oka.Grauert.Layers
