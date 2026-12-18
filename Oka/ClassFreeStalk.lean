module

public import Oka.ClassFreeCriterion
public import Oka.FlatFamilyPowers

/-! Under the outgoing lift test, local freeness at the stalk is controlled by the incoming matrix. -/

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
variable {J K L : Type}
include r b hM h hp

theorem GoodCover.free_at_iff :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) q ⊥ F G →
      KernelLift (maximal D p) G →
      (LocalRank.FreeAt c (Parameter.image u M q) p ↔ KernelLift (maximal D p) F) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := structureAt c (Parameter.image u M q) p
  dsimp only
  intro F G m e
  rw [maximal_eq D b p] at e ⊢
  obtain ⟨_,G',_,_,_,v⟩ := id m
  obtain ⟨_,H',_,_⟩ := v.next
  have := G'.finite
  have := H'.finite
  exact Presents.free_iff (D := r.classes u c b hM h hp q)
    (fun z => r.acts u c b hM h hp q z) m (split_iff_lift.mpr e)
end Oka.Grauert.Perfect
