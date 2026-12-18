module

public import Oka.FormalLiftsCriterion

/-! The equation can also be tested on the derived stalks of all powers of a list of functions vanishing at the point. The common zero set can have arbitrary dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)

def Modulo (v : E u q c p N) (n : ℕ) : Prop :=
  ∃ y, pushMap u q c p (termMap u w l n) y = toCut u q c p N (mixed l n) v

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem modulo_image (v : E u q c p N) {x : E u q c p M} (h : pushMap u q c p w x = v)
    (n : ℕ) : Modulo u w q c p l v n :=
  ⟨toCut u q c p M (mixed l n) x,
    (toCut_natural u q c p w (Refines.refl _) x).trans (congrArg _ h)⟩

include a b hf hM hk hN

theorem ideal_approximation (n : ℕ) :
    ∃ r : ℕ, ∀ j ≥ r, ∀ (q : ℕ) (v : E u q c p N), Modulo u w q c p l v j →
      ∃ x : E u q c p M, InPower c p (germIdeal p l) (Parameter.image u N q) n
        (v - pushMap u q c p w x) := by
  obtain ⟨k,_,hb⟩ := Adic.estimate u N c p a b hk hN l n
  obtain ⟨r,_,ha⟩ := Adic.estimate u M c p a b hf hM l k
  refine ⟨r,?_⟩
  rintro j hj q v ⟨y,hy⟩
  have e := ha.deeper (mixed_le l hj)
  obtain ⟨x,hx⟩ := e.lift q ⟨y,rfl⟩
  refine ⟨x,?_⟩
  let _ := StalkRing.ring D p
  let _ := structureAt c (Parameter.image u N q) p
  unfold InPower
  rw [← germIdeal_power p D l n]
  apply (mem_germIdeal c _ p D _ _).mpr
  apply hb.kernel q
  rw [map_sub,← toCut_natural u q c p w (Refines.refl (mixed l k)),hx]
  change toCut u q c p N (mixed l k) v - pushMap u q c p (termMap u w l k)
    (Adic.step u q c p M e.refines y) = 0
  have he : pushMap u q c p (termMap u w l k) (Adic.step u q c p M e.refines y) =
      Adic.step u q c p N e.refines (pushMap u q c p (termMap u w l j) y) := by
    rw [Adic.step,Adic.step,← push_comp,← push_comp,termMap,termMap,
      arrow_comp,arrow_comp,Category.id_comp,Category.comp_id]
  rw [he,hy,step_toCut,sub_self]

theorem ideal_iff (h : Vanishes D l p) (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔
      ∀ n : ℕ, ∃ j ≥ n, Modulo u w q c p l v j := by
  refine ⟨fun ⟨_,e⟩ n => ⟨n,le_rfl,modulo_image u w q c p l v e n⟩,?_⟩
  intro k
  have hi : germIdeal p l ≠ ⊤ := ne_top_of_le_ne_top (maximal_ne_top p D b)
    ((germIdeal_maximal p D l).mpr h)
  apply image_closed D b c p (germIdeal p l) (((direct u.σ).rightDerived q).map w)
    (grauert_on_support u a b hf hM q).1 (grauert_on_support u a b hk hN q) hi
  intro n
  obtain ⟨r,hr⟩ := ideal_approximation u w c p l a b hf hM hk hN n
  obtain ⟨j,hj,e⟩ := k r
  exact hr j hj q v e
end Oka.Grauert.FormalLifts
