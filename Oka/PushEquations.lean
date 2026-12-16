module

public import Oka.PushFinite

/-! Encode membership in the relation module by a simultaneous system over the pushed ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of X)} {S : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M : SheafOfModules R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
local notation "N" => push σ (SheafOfModules.unit R)

variable [Fintype I] [Fintype L]

theorem equation_push (s : I → Sec (push σ M) U) (i : V ≤ U) (a : I → Coeff S V) :
    Equation (push σ M) s i a ↔
      Equation M (fun u => upstairs σ M U (s u)) (pre_le f i) (fun u => pull σ V (a u)) := by
  unfold Equation
  rw [← (upstairs σ M V).injective.eq_iff,map_sum,map_zero]
  rfl

def block (G : L → I → Coeff R (pre f V)) (u : I) : I ⊕ L → Sec (N) V :=
  fun z => (ringUp σ V).symm
    (Sum.elim (fun i => if i = u then 1 else 0) (fun l => -G l u) z)

theorem block_iff (G : L → I → Coeff R (pre f V)) (u : I) (j : W ≤ V) (a : I ⊕ L → Coeff S W) :
    Equation (N) (block σ G u) j a ↔
      (∑ l, pull σ W (a (.inr l)) * ρ R (pre_le f j) (G l u)) = pull σ W (a (.inl u)) := by
  unfold Equation
  rw [← (ringUp σ W).injective.eq_iff,map_sum,map_zero,Fintype.sum_sum_type]
  have he (i : I) : ringUp σ W (a (.inl i) • rst (N) j (block σ G u (.inl i))) =
      if i = u then pull σ W (a (.inl i)) else 0 := by
    rw [ringUp_smul,ringUp_rst]
    by_cases hi : i = u <;> simp [block,hi]
  have he' (l : L) : ringUp σ W (a (.inr l) • rst (N) j (block σ G u (.inr l))) =
      -(pull σ W (a (.inr l)) * ρ R (pre_le f j) (G l u)) := by
    rw [ringUp_smul,ringUp_rst]
    simp [block]
  simp only [he,he',Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg,sub_eq_zero,eq_comm]

theorem equation_combine {A B : Opens X} (s : I → Sec M D) (i : A ≤ D)
    (G : L → I → Coeff R A) (hG : ∀ l, Equation M s i (G l))
    (j : B ≤ A) (a : I → Coeff R B) (b : L → Coeff R B)
    (hb : ∀ u, (∑ l, b l * ρ R j (G l u)) = a u) :
    Equation M s (j.trans i) a := by
  have ha : a = fun u => ∑ l, b l * ρ R j (G l u) := funext fun u => (hb u).symm
  rw [ha]
  apply (eliminate M s i G j b).mp
  have he (l : L) : (∑ u, G l u • rst M i (s u)) = 0 := hG l
  simp only [Equation,he,rst_zero,smul_zero,Finset.sum_const_zero]

end Oka.Transfer
