module

public import Oka.FlatChangeClasses

/-! On a good cover, surjectivity of the comparison is the outgoing relation lifting test. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)

variable (p) (r : GoodCover R B f Ω l) (b : Atlas B) (hM : Coherent R M)
variable (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O) (q : ℕ)
variable (s : List (Coeff S ⊤)) {J K L : Type}
variable (ht : let _ := StalkRing.ring D p
               TermFlat (terms u c Ω l p M))
include r b hM h hp ht

theorem GoodCover.ready_compare :
    let _ := StalkRing.ring D p
    ∀ {G : Block (terms u c Ω l p M) (q+1) J K},
    Ready ⊥ (terms u c Ω l p M) (q+1) G →
      (Function.Surjective (Adic.compare u M q c p s) ↔ KernelLift (germIdeal p s) G.out) := by
  let _ := StalkRing.ring D p
  dsimp only
  intro G m
  exact (RegularSequence.onto_iff u M q c p s).trans
    (m.onto_iff (r.modulo u p c b hM s) ht (r.cut_induces u p c b hM h hp q s))

theorem GoodCover.lift_compare :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) q ⊥ F G →
      (Function.Surjective (Adic.compare u M q c p s) ↔ KernelLift (germIdeal p s) G) := by
  let _ := StalkRing.ring D p
  dsimp only
  rintro F G ⟨_,_,_,rfl,_,v⟩
  exact r.ready_compare u p c b hM h hp q s ht v
end Oka.Grauert.Perfect

