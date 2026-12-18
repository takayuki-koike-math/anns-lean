module

public import Oka.TraceFrameQuotient

/-! The basis vectors are the restricted cohomology classes, with arbitrary germ coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank RegularSequence Stein.Thickening TraceChange TraceTower StalkRing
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {I : Type} [Fintype I] [T2Space X] (hf : ProperSupport f M)
variable (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable {J : Ideal (stalk S p)} {v : M ⟶ N}
variable (t : TraceChange.Reduces u.σ p q J v)

omit [T2Space X] in
theorem evaluate_single (i : I) (a : stalk S p) :
    evaluate u q p x (Pi.single i a) = a • columns u q p x i := by
  rw [evaluate,Fintype.linearCombination_apply]
  simp [Pi.single_apply,ite_smul]

theorem basis_single (i : I) :
    basis u q c p hf x h (Pi.single i 1) = columns u q p x i :=
  (evaluate_single u q p x i 1).trans (one_smul _ _)

theorem quotient_single (i : I) (a : stalk S p) :
    let _ := StalkRing.ring D p
    quotient u q c p hf x h t (Pi.single i (Ideal.Quotient.mk J a)) =
      a • induced u.σ p q v (columns u q p x i) := by
  let _ := StalkRing.ring D p
  dsimp only
  have e : modIdeal J I (Pi.single i a) = Pi.single i (Ideal.Quotient.mk J a) := by
    funext j
    change Ideal.Quotient.mk J ((Pi.single i a : I → stalk S p) j) = _
    by_cases hji : j = i <;> simp [hji]
  rw [← e,quotient_apply,evaluate_single,map_smul]

theorem quotient_unit (i : I) :
    let _ := StalkRing.ring D p
    quotient u q c p hf x h t (Pi.single i 1) =
      induced u.σ p q v (columns u q p x i) := by
  let _ := StalkRing.ring D p
  simpa only [map_one,one_smul] using quotient_single u q c p hf x h t i 1

theorem quotient_sum (z : I → stalk S p) :
    let _ := StalkRing.ring D p
    quotient u q c p hf x h t (modIdeal J I z) =
      ∑ i, z i • induced u.σ p q v (columns u q p x i) := by
  let _ := StalkRing.ring D p
  dsimp only
  rw [quotient_apply,evaluate,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
end Oka.Grauert.TraceFrame
