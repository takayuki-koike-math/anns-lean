module

public import Oka.ConstructibleOpenPiece
public import Oka.AnalyticDimensionMaximalAt

/-! Decreasing analytic filtrations with dense differences. Each step costs at least one local dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}

structure AnalyticFiltration (X : AnalyticSpace) where
  level : ℕ → Set X
  first : level 0 = univ
  analytic : ∀ n, AnalyticSubset X.A (level n)
  nested : ∀ n, level (n+1) ⊆ level n
  full : ∀ n, closure (level n \ level (n+1)) = level n

namespace AnalyticFiltration
variable (P : AnalyticFiltration X)

def layer (n : ℕ) := P.level n \ P.level (n+1)

theorem antitone : Antitone P.level :=
  antitone_nat_of_succ_le P.nested

theorem disjoint (t : m < n) : Disjoint (P.layer m) (P.layer n) :=
  disjoint_left.mpr fun _ h k => h.2 (P.antitone t k.1)

theorem locally_closed (n : ℕ) : IsLocallyClosed (P.layer n) :=
  ⟨_,_,(P.analytic (n+1)).closed.isOpen_compl,(P.analytic n).closed,by ext x; exact and_comm⟩

theorem layer_closure (n : ℕ) : closure (P.layer n) = P.level n := P.full n

theorem drop (t : x ∈ P.level (n+1)) :
    localDim X.A (P.level (n+1)) x + 1 ≤ localDim X.A (P.level n) x :=
  drop_dense X.atlas (P.analytic n) (P.analytic (n+1)) (P.nested n) (P.full n) t

theorem bound (t : x ∈ P.level n) :
    localDim X.A (P.level n) x + n ≤ localDim X.A univ x := by
  induction n with
  | zero => rw [Nat.cast_zero,add_zero,P.first]
  | succ n ih =>
    rw [Nat.cast_succ,add_comm (n : WithBot ℕ∞),← add_assoc]
    exact (add_le_add_left (P.drop t) _).trans (ih (P.nested _ t))

theorem index_le (t : x ∈ P.level n) : (n : WithBot ℕ∞) ≤ localDim X.A univ x := by
  obtain ⟨d,e⟩ := localDim_finite X.atlas t
  apply le_trans _ (P.bound t)
  rw [e]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem terminates (t : localDim X.A univ x ≤ d) : x ∉ P.level (d+1) :=
  fun w => Nat.not_succ_le_self d (Nat.cast_le.mp ((P.index_le w).trans t))

theorem finite (b : Bounded X.A univ d) : P.level (d+1) = ∅ :=
  eq_empty_of_forall_notMem fun x => P.terminates (b x (mem_univ x))

end AnalyticFiltration
end Oka.Grauert.AnalyticSpace
