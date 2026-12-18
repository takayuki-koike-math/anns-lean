module

public import Oka.SplitExtensionNil

/-! Combine local generators of the original reduction kernel and of the new square-zero ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

variable {J : Type} [Fintype I] [Fintype J]
variable (a : I → Coeff R U) (b : J → Sec M V)

def family : I ⊕ J → Pair T M (U ⊓ V) :=
  Sum.elim (fun i => incl T M _ (ρ R inf_le_left (a i)))
    (fun j => nil T M _ (rst M inf_le_right (b j)))

omit [Fintype I] [Fintype J] in
theorem family_zero (d : ∀ i, T.map U (a i) = 0) (i : I ⊕ J) :
    ringPart (reduction T M) (U ⊓ V) (family T M a b i) = 0 := by
  cases i with
  | inl i =>
    change T.map _ (ρ R inf_le_left (a i)) = 0
    rw [T.map_res,d,map_zero]
  | inr j => exact map_zero (T.map (U ⊓ V))

theorem family_sum (l : P ≤ U ⊓ V) (c : I → Coeff R P) (d : J → Coeff R P)
    (s : Pair T M P)
    (e : (∑ i, c i * ρ R (l.trans inf_le_left) (a i)) = s.fst)
    (h : (∑ j, d j • rst M (l.trans inf_le_right) (b j)) = s.snd) :
    (∑ k, incl T M P (Sum.elim c d k) * cut T M l (family T M a b k)) = s := by
  rw [Fintype.sum_sum_type]
  refine Eq.trans ?_ (parts T M s)
  rw [← e,← h,map_sum,map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change incl T M _ (c i) * cut T M l (incl T M _ (ρ R inf_le_left (a i))) = _
    rw [cut_incl,rr,map_mul]
  · apply Finset.sum_congr rfl
    intro j _
    change incl T M _ (d j) * cut T M l (nil T M _ (rst M inf_le_right (b j))) = _
    rw [cut_nil,rst_rst,scale]

theorem restrict_sum (i : Q ≤ U) (c : I → Coeff R Q)
    {t : Coeff R Q} (e : (∑ j, c j * ρ R i (a j)) = t) (l : P ≤ Q) :
    (∑ j, ρ R l (c j) * ρ R (l.trans i) (a j)) = ρ R l t := by
  rw [← e,map_sum]
  simp only [map_mul,rr]
end Oka.Grauert.SplitExtension
