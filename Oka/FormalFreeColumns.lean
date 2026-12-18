module

public import Oka.FormalFreeLift

/-! Pulling arbitrary formal columns back along the canonical completed comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (hj : P p ≠ ⊤)
variable (w : I → threads u q p d M l)

def Basis : Prop :=
  let _ := onThreads u q p d l M
  Function.Bijective (Fintype.linearCombination (baseRing D p P) w)

abbrev vectors (i : I) : completion u q p M P :=
  (CompletedAction.equiv u q c p d l M a b hf hM).symm (w i)

theorem vector_basis (t : Basis u q p d l w) :
    let _ := StalkRing.ring D p
    Function.Bijective (Fintype.linearCombination (baseRing D p P)
      (vectors u q c p d l a b hf hM w)) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let e := CompletedAction.equiv u q c p d l M a b hf hM
  have h : ⇑(Fintype.linearCombination (baseRing D p P) (vectors u q c p d l a b hf hM w)) =
      ⇑e.symm ∘ ⇑(Fintype.linearCombination (baseRing D p P) w) := by
    funext z
    rw [Function.comp_apply,Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => (e.symm.map_smul (z i) (w i)).symm
  dsimp only
  rw [h]
  exact e.symm.bijective.comp t

include hj in
theorem representatives (t : Basis u q p d l w) (n : ℕ) :
    let _ := StalkRing.ring D p
    ∃ v : I → TraceTower.H u.σ p M q,
      Function.Bijective (Fintype.linearCombination (stalk S p) v) ∧
        Matches (P p) (vectors u q c p d l a b hf hM w) v n :=
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := StalkRing.noetherian D b p
  let _ : Module.Finite (stalk S p) (TraceTower.H u.σ p M q) := TraceFamily.finite u q c p a b hf hM
  lift_basis (P p) _ hj (vector_basis u q c p d l a b hf hM w t) n
end Oka.Grauert.FormalFree
