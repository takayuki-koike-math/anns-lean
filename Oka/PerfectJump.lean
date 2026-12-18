module

public import Oka.PerfectStalk
public import Oka.FibreAnalytic

/-! Jump sets for a family computed by two matrices. A rank-sum condition is a finite union of pairs of determinantal conditions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {U V : Opens Y} {p : Y}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def rankAt (B : Functions Y) (v : Matrix J I (Coeff B.R U)) (y : Y) :=
  if h : y ∈ U then (v.map (B.ev ⟨y,h⟩)).rank else 0

def MatricesAt (B : Functions Y) (h : Y → ℕ) (p : Y) : Prop :=
  ∃ (V : Opens Y), p ∈ V ∧
    ∃ (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K)
      (A : Matrix J I (Coeff B.R V)) (D : Matrix K J (Coeff B.R V)),
      ∀ x : V, h x.val + (A.map (B.ev x)).rank + (D.map (B.ev x)).rank = Fintype.card J

omit [Fintype I] [Fintype J] in
theorem rank_on (v : Matrix J I (Coeff B.R U)) (x : U) :
    rankAt B v x.val = (v.map (B.ev x)).rank := dite_eq_left x.property

theorem rank_lt (v : Matrix J I (Coeff B.R U)) (hp : p ∈ U) (j : ℕ) :
    EquationsAt B {y | rankAt B v y < j} p :=
  LocalRank.analytic_rank_lt p v hp j (fun x => by rw [mem_ofPred_eq,rank_on])

variable {h : Y → ℕ}

theorem MatricesAt.equations (m : MatricesAt B h p) (j : ℕ) :
    EquationsAt B {y | j ≤ h y} p := by
  obtain ⟨V,hp,I,J,K,_,_,_,A,D,e⟩ := m
  let r := Fintype.card J
  have l (i : Fin (r+1)) := (rank_lt A hp (i.val+1)).inter
    (rank_lt D hp (r+1-i.val-j))
  apply (EquationsAt.finite_union l).congr
  filter_upwards [V.isOpen.mem_nhds hp] with y hy
  have w : h y + rankAt B A y + rankAt B D y = r := by
    rw [show rankAt B A y = _ from rank_on A ⟨y,hy⟩,
      show rankAt B D y = _ from rank_on D ⟨y,hy⟩]
    exact e ⟨y,hy⟩
  simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨i,hi,ht⟩
    omega
  · intro t
    exact ⟨⟨rankAt B A y,by omega⟩,Nat.lt_succ_self _,by dsimp; omega⟩

theorem jump (m : ∀ y, MatricesAt B h y) (j : ℕ) : AnalyticSubset B {y | j ≤ h y} :=
  analytic_iff_equations.mpr (fun y => (m y).equations j)

theorem upper (m : ∀ y, MatricesAt B h y) : UpperSemicontinuous h := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun j => ?_
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_le] using
    (jump m j).closed.isOpen_compl
end Oka.Grauert.Perfect
