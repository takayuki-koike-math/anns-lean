module

public import Oka.IdealTowerNatural

/-! Transition maps between arbitrary local powers are quotient maps on higher images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

variable (l : Local P) (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
variable (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y))

include a b hf hM hr flat surj l in
theorem local_transition (r : Local Q) (i : P ≤ Q) :
    Presents c Q (higher u q (change T d (𝟙 M) hM.1 (r.pulled u) (pulled_mono u i))) := by
  have e : zeros Q ⊆ zeros P := by
    intro y hy h
    exact hy (top_unique (h ▸ i y))
  have t := local_proj u q c d a b hf hM hr r (fun y hy => flat y (e hy))
    (fun y hy => surj y (e hy))
  have := (local_proj u q c d a b hf hM hr l flat surj).1
  apply t.cancel c (v := higher u q (proj d (pulled u P) M))
  rw [higher,higher,higher,← Functor.map_comp,change_comm,Category.id_comp]

include a b hf hM hr flat surj l in
theorem local_tower {n m : ℕ} (e : n ≤ m) :
    Presents c (power D P n) (higher u q (change T d (𝟙 M) hM.1
      ((l.pow D n).pulled u) (pulled_mono u (power_le D P e)))) := by
  have j : zeros (power D P m) ⊆ zeros P := by
    intro y hy h
    apply hy
    let _ := StalkRing.ring D y
    change P y ^ m = ⊤
    rw [h,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
  exact local_transition u q c d a b hf hM hr (l.pow D m)
    (fun y hy => flat y (j hy)) (fun y hy => surj y (j hy))
    (l.pow D n) (power_le D P e)
end Oka.Grauert.IdealFamily
