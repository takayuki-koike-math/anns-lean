module

public import Oka.BoundedTorsionLocal
public import Oka.NilpotentLayers

/-! The exponent bound lifts through each nilpotent layer. Only finite type is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PowerBound
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R} {M : SheafOfModules.{0} S}
variable {D : Thickening S B} {z : Coeff S ⊤} {n : ℕ}


theorem pow_pow (m n : ℕ) (x : Sec M U) :
    powAct (M := M) z m (powAct (M := M) z n x) = powAct (M := M) z (m+n) x := by
  unfold powAct
  rw [pow_add,map_mul,mul_smul]

theorem graded (D : Thickening S B) (x : Sec M U) (m : ℕ) :
    D.q M U (powAct (M := M) z m x) =
      powAct (M := D.graded M) (D.map ⊤ z) m (D.q M U x) := by
  unfold powAct
  rw [D.q_smul,D.map_res,map_pow]

theorem step {k : ℕ} (h : Holds p (D.part M) z n)
    (g : Holds p (D.graded M) (D.map ⊤ z) k) : Holds p M z (n+k) := by
  intro U hp x m hm
  obtain ⟨V,i,hv,he⟩ := g hp (D.q M U x) m (by rw [← graded,hm,map_zero])
  rw [← D.q_res,← graded] at he
  let y : Sec (D.part M) V :=
    ⟨powAct (M := M) z k (rst M i x),D.reduce_zero _ he⟩
  have hy : powAct (M := D.part M) z m y = 0 := by
    apply Subtype.ext
    change powAct (M := M) z m (powAct (M := M) z k (rst M i x)) = 0
    rw [pow_pow,Nat.add_comm,← pow_pow,← restrict,hm,rst_zero,powAct,smul_zero]
  obtain ⟨W,j,hw,hw'⟩ := h hv y m hy
  have hz : powAct (M := M) z n (rst M j (powAct (M := M) z k (rst M i x))) = 0 :=
    congrArg Subtype.val hw'
  rw [restrict,rst_rst,pow_pow] at hz
  exact ⟨W,j.trans i,hw,hz⟩

theorem finite_layer (D : Thickening S B) (h : M.IsFiniteType) (k : ℕ) :
    (D.layer M k).IsFiniteType := by
  induction k with
  | zero => exact h
  | succ k ih => exact D.part_finite ih

theorem bounded (D : Thickening S B) (b : Atlas B) (p : Y) (z : Coeff S ⊤)
    (h : M.IsFiniteType) : ∃ n, Holds p M z n := by
  obtain ⟨U,hp,k,hk⟩ := D.nil p
  have ht (j : ℕ) (hj : j ≤ k) : ∃ n, Holds p (D.layer M j) z n := by
    induction hj using Nat.decreasingInduction with
    | self =>
      refine ⟨0,?_⟩
      intro V hv x m hm
      refine ⟨V ⊓ U,inf_le_left,⟨hv,hp⟩,?_⟩
      have he := D.kills_res hk (inf_le_right (a := V))
      rw [map_one] at he
      rw [powAct,pow_zero,map_one]
      exact D.annihilate he le_rfl _
    | of_succ j _ ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hh⟩ := reduced b p (D.map ⊤ z) (D.graded_finite (finite_layer D h j))
      exact ⟨n+m,step (D := D) (M := D.layer M j) hn hh⟩
  exact ht 0 (Nat.zero_le _)

end Oka.Grauert.PowerBound
