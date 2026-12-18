module

public import Oka.FlatChangeSplit
public import Oka.MatrixCutLocal

/-! All powers of an ideal of the stalk in one system of local equations. -/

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
variable {J K L : Type} {H : Ideal (stalk S p)}

theorem comap_inverse {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : Ideal R) :
    P.comap e.symm.toRingHom = Ideal.map e P := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  change e.symm (e y) ∈ P ↔ y ∈ Ideal.comap e (Ideal.map e P)
  rw [e.symm_apply_apply,Ideal.comap_map_of_bijective e e.bijective]

theorem powers_transport (D : Thickening S B) (P : Equations S p H) (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := StalkRing.ring (openThick D P.U) P.x
    (germIdeal P.x (mixed P.list n)).comap
      (StalkRing.fromOpen S P.U P.x).symm.toRingHom = H ^ n := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.ring (openThick D P.U) P.x
  dsimp only
  rw [germIdeal_power P.x (openThick D P.U),comap_inverse,Ideal.map_pow]
  exact congrArg (· ^ n) P.eq
end Oka.Grauert.Perfect
