module

public import Oka.FormalFreeColumns

/-! Matching completed germs implies exact agreement of their actual infinitesimal fibre classes. -/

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

variable (v : I → TraceTower.H u.σ p M q)

omit [Fintype I] in
theorem jet_eq (n : ℕ) :
    let _ := StalkRing.ring D p
    Matches (P p) (vectors u q c p d l a b hf hM w) v n →
      ∀ i, send u q p d P M n (v i) = ev u q p d M l n (w i) := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  let e := CompletedAction.equiv u q c p d l M a b hf hM
  dsimp only
  intro h i
  have k := congrArg (TraceTower.compare u q p d M l n) (h i).symm
  have t : send u q p d P M n (v i) = ev u q p d M l n (e (e.symm (w i))) := k
  rwa [LinearEquiv.apply_symm_apply] at t

omit [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem at_stalk :
    Function.Bijective (Fintype.linearCombination (stalk S p) v) ↔
      Function.Bijective (synthesized c (Parameter.image u M q) p
        (fun i => (TraceFormal.linear u q c p hf).symm (v i))) := by
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  let e := (TraceFormal.linear u q c p hf).symm
  have eq : ⇑(synthesized c (Parameter.image u M q) p (fun i => e (v i))) =
      ⇑e ∘ ⇑(Fintype.linearCombination (stalk S p) v) := by
    funext z
    rw [synthesized,Function.comp_apply,Fintype.linearCombination_apply,
      Fintype.linearCombination_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => (e.map_smul (z i) (v i)).symm
  exact ((congrArg Function.Bijective eq).to_iff.trans (e.bijective.of_comp_iff' _)).symm
end Oka.Grauert.FormalFree
