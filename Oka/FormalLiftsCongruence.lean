module

public import Oka.FormalLiftsZeroth

/-! Convergent solutions in a neighbourhood from separately solvable congruences. A solution at each order may live over a different base open and need not lift to the next order. -/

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

def Congruence (s : Sec N ⊤) (n : ℕ) : Prop :=
  Around (f := f) (termMap u w l n) p (action (out u N (mixed l n)) ⊤ s)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem congruence_iff (s : Sec N ⊤) (n : ℕ) :
    Congruence u w p l s n ↔
    Modulo u w 0 c p l (vector u c p N (V := ⊤) trivial s) n := by
  rw [Congruence,← zero_iff u _ c,Modulo,toCut,vector_map]
  rfl

include u a b hf hM hk hN c

theorem converge (h : Vanishes D l p) (s : Sec N ⊤) :
    Around (f := f) w p s ↔ ∀ n : ℕ, ∃ j ≥ n, Congruence u w p l s j := by
  rw [← zero_iff u w c,ideal_iff u w 0 c p l a b hf hM hk hN h]
  exact forall_congr' fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (congruence_iff u w c p l s _).symm

theorem converge_all (h : Vanishes D l p) (s : Sec N ⊤) :
    Around (f := f) w p s ↔ ∀ n : ℕ, Congruence u w p l s n := by
  refine ⟨?_,fun e => (converge u w c p l a b hf hM hk hN h s).mpr
    (fun n => ⟨n,le_rfl,e n⟩)⟩
  intro e n
  obtain ⟨x,hx⟩ := (zero_iff u w c p s).mpr e
  exact (congruence_iff u w c p l s n).mpr (modulo_image u w 0 c p l _ hx n)
end Oka.Grauert.FormalLifts
