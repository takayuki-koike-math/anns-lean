module

public import Oka.TraceLongLift

/-! Exactness for inverse limits of fibre cohomology follows from exactness on completed finite stalk modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLong
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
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
variable {P Q : Ideals S} (l : Local P)
variable (hn : ProperSupport f N) (hN : Coherent R N)
variable {F : SheafOfModules.{0} R} (hk : ProperSupport f F) (hF : Coherent R F)
variable {r s : ℕ}

variable {q}
variable (v : H u.σ p M q →ₗ[StalkRing.stalk S p] H u.σ p N r)
variable (w : H u.σ p N r →ₗ[StalkRing.stalk S p] H u.σ p F s)

include a b c hn hN hk hF in
theorem complete_exact (P : Ideals S) (i : Function.Exact v w) :
    Function.Exact (complete u p P v) (complete u p P w) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.noetherian D b p
  let _ := finite u r c p a b hn hN
  let _ := finite u s c p a b hk hF
  exact FormalComparison.middle (P p) v w i

theorem lift_exact (i : Function.Exact v w) :
    Function.Exact (lift u c p d a b hf hM l hn hN v)
      (lift u c p d a b hn hN l hk hF w) := by
  intro x
  let h := TraceFormal.equiv u r c p d a b hn hN l
  obtain ⟨x,rfl⟩ := h.surjective x
  unfold h
  rw [lift_equiv,map_eq_zero_iff _ (LinearEquiv.injective _),
    complete_exact u c p a b hn hN hk hF v w P i x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,lift_equiv u c p d a b hf hM l hn hN v y⟩
  · rintro ⟨y,e⟩
    obtain ⟨z,rfl⟩ := (TraceFormal.equiv u q c p d a b hf hM l).surjective y
    rw [lift_equiv] at e
    exact ⟨z,h.injective e⟩

theorem lift_comp (x : threads u q p d M l) :
    lift u c p d a b hn hN l hk hF w (lift u c p d a b hf hM l hn hN v x) =
    lift u c p d a b hf hM l hk hF (w.comp v) x := by
  obtain ⟨x,rfl⟩ := (TraceFormal.equiv u q c p d a b hf hM l).surjective x
  rw [lift_equiv,lift_equiv,lift_equiv,complete_comp]
end Oka.Grauert.TraceLong
