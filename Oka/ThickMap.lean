module

public import Oka.ThickScalars
public import Oka.CechSequence
public import Oka.ClosedComposition

/-! Morphisms between nilpotent thickenings. The square is required to commute on the actual structure sheaves. The exact direct image along the reduction of the target can be composed after derivation. -/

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


/-- A morphism on the thickened spaces lying over a holomorphic map on the reductions. -/
structure Lift (T : Thickening R A) (D : Thickening S B) (g : Map A B f) where
  σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R
  square : ∀ (V : Opens Y) (a : Coeff S V),
    T.map (pre f V) (pull σ V a) = pull g.ringMap V (D.map V a)

variable (D g) in
abbrev bottom : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj A.R :=
  D.π ≫ g.ringMap

def bottomIso (D : Thickening S B) (g : Map A B f) :
    direct g.ringMap ⋙ forget D ≅ direct (bottom D g) := Iso.refl _

def derivedBottom [T2Space Y] (D : Thickening S B) (g : Map A B f)
    (L : SheafOfModules.{0} A.R) (q : ℕ) :
    (forget D).obj (imageModule g q L) ≅ ((direct (bottom D g)).rightDerived q).obj L := by
  let J := injectiveResolution L
  let c := ComplexShape.up ℕ
  let K := ((direct g.ringMap).mapHomologicalComplex c).obj J.cocomplex
  haveI : (forget D).PreservesHomology := preserves_homology (π D) finite_id
  let t := Functor.mapHomologicalComplexCompIso (bottomIso D g) c
  exact (forget D).mapIso (J.isoRightDerivedObj (direct g.ringMap) q) ≪≫
    ((K.sc q).mapHomologyIso (forget D)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ c q).mapIso (t.app J.cocomplex) ≪≫
    (J.isoRightDerivedObj _ q).symm

open Cech
variable (T) in
def asGraded (x : Co (T.quotient M) Ω U l n) : Co (T.graded M) Ω U l n := fun t => x t

theorem delta {x : Co (T.quotient M) Ω U l n} : δ (asGraded T x) = asGraded T (δ x) := by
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
      · change res le_rfl inf_le_left (asGraded T (fst x)) - δ (asGraded T (snd x)) = _
        rw [ih]
        rfl

variable (u : Lift T D g)
include u in
theorem mul_co (s : Coeff S P) (x : Co (T.quotient M) Ω (pre f P) l n) :
    asGraded T (mul (pull u.σ P s) x) =
      mul (pull (bottom D g) P s) (asGraded T x) := by
  funext j
  let i := area_le (Ω := Ω) (U := pre f P) j
  have e : ρ A.R i (pull (bottom D g) P s) = T.map _ (ρ R i (pull u.σ P s)) :=
    (congrArg (ρ A.R i) (u.square P s).symm).trans (T.map_res i _).symm
  change _ = T.act (ρ A.R i (pull (bottom D g) P s)) (x j)
  rw [e,T.act_map]
  rfl

end Oka.Grauert.Layers
