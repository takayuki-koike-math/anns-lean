module

public import Oka.RegularAction

/-! Detect a regular list on the source by weak regularity on all its stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {D : Thickening S B} (c : ℂ →+* Coeff S ⊤)
variable {L K N : SheafOfModules.{0} S} {l : List (Coeff S ⊤)}

theorem monic (e : L ⟶ K) :
    Mono e ↔ ∀ x, Function.Injective (morph c x e) := by
  refine ⟨fun _ x => ComplexStalk.injective c e x,fun h => ?_⟩
  have inj (U : Opens Y) : Function.Injective (action e U) := by
    intro s t eq
    have a (x : U) : ComplexStalk.germ c L x.property s =
        ComplexStalk.germ c L x.property t := by
      apply h x
      rw [morph_germ,morph_germ,eq]
    choose V hx i j r using fun x => ComplexStalk.common (a x)
    exact local_eq L i (fun x hx' => ⟨⟨x,hx'⟩,hx _⟩) s t r
  constructor
  intro P v w h
  ext U x
  apply inj U.unop
  rw [action_comp,action_comp,h]

variable {X : Type} [TopologicalSpace X]
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}

variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (d : ℂ →+* Coeff R ⊤)
variable {z w : Coeff S ⊤}

theorem source_cons (x : X) :
    Weak T d x M ((z :: l).map (pull u.σ ⊤)) ↔
      Function.Injective (scale T d M x (pull u.σ ⊤ z)) ∧
        Weak T d x (fibre u M z) (l.map (pull u.σ ⊤)) :=
  weak_cons T d x _ (proj u M z) (ComplexStalk.onto d x _) (fun y =>
    ComplexStalk.exact d x (ShortComplex.exact_cokernel (times T M (pull u.σ ⊤ z))) y)

theorem on_stalks :
    RegularOn u M l ↔ ∀ x, Weak T d x M (l.map (pull u.σ ⊤)) := by
  induction l generalizing M with
  | nil =>
    refine iff_of_true trivial fun x => ?_
    let _ := StalkRing.ring T x
    let _ := structureAt d M x
    exact IsWeaklyRegular.nil (stalk R x) (G d M x)
  | cons z l ih =>
    rw [regular_cons,ih]
    simp only [source_cons,forall_and]
    exact and_congr_left fun _ => monic d _
end Oka.Grauert.RegularSequence
