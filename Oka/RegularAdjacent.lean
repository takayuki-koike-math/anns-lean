module

public import Oka.RegularAction

/-! Under surjectivity in degree q+1, base change in degree q is equivalent to weak regularity of the parameters on the original degree q+1 image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

theorem weak_head {L : SheafOfModules.{0} S} (h : Weak D c p L (z :: l)) :
    Function.Injective (scale D c L p z) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c L p
  have k := ((isWeaklyRegular_cons_iff (G c L p) (global S p z) (l.map (global S p))).mp h).1
  intro x y e
  apply k
  exact (global_act c L p D z x).trans (e.trans (global_act c L p D z y).symm)

theorem image_cons (hz : FactorIso u M c p z)
    (e : Function.Surjective (pushMap u q c p (proj u M z))) :
    Weak D c p (Parameter.image u M q) (z :: l) ↔
      Function.Injective (scale D c (Parameter.image u M q) p z) ∧
        Weak D c p (Parameter.image u (fibre u M z) q) l :=
  weak_cons D c p z (res u M z q) e (factor_kernel u M q c p hz)


variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a b hf hM

theorem stagewise_iff (h : Resolves u M c p l) (hv : Vanishes D l p)
    (e : Function.Surjective (toCut u q c p M l)) :
    Stagewise u M q c p l ↔ Weak D c p (Parameter.image u M q) l := by
  induction l generalizing M with
  | nil =>
    let _ := StalkRing.ring D p
    let _ := structureAt c (Parameter.image u M q) p
    exact iff_of_true trivial (IsWeaklyRegular.nil (stalk S p) (E u q c p M))
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (resolves_cons u M c p).mp h
    have v : Vanishes D l p := fun t ht => hv t (List.mem_cons_of_mem _ ht)
    have zf := hf.mono (fibre_support u M z)
    have zm := fibre_coherent u M z hM
    have k := tail_onto u M q c p e
    have i := injective_of_onto u (fibre u M z) q c p a b zf zm hl v k
    rw [stagewise_cons,image_cons u M q c p hz (head_onto u M q c p a b hf hM v i e),
      ih _ zf zm hl v k]

theorem adjacent (h : Resolves u M c p l) (hv : Vanishes D l p)
    (e : Function.Surjective (Adic.compare u M (q+1) c p l)) :
    Function.Bijective (Adic.compare u M q c p l) ↔
      Weak D c p (Parameter.image u M (q+1)) l :=
  (criterion u M q c p a b hf hM h hv).trans
    (stagewise_iff u M _ c p a b hf hM h hv ((onto_iff u M _ c p l).mp e))
end Oka.Grauert.RegularSequence
