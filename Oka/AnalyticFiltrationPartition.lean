module

public import Oka.AnalyticFiltrationBasic

/-! Local finiteness, compact termination and the frontier property of analytic layers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable (P : AnalyticFiltration X)

theorem ends (x : X) : ∃ n, x ∉ P.level n := by
  obtain ⟨d,e⟩ := localDim_finite X.atlas (mem_univ x)
  exact ⟨d+1,P.terminates e.le⟩

theorem at_most_one (u : x ∈ P.layer m) (v : x ∈ P.layer n) : m = n := by
  rcases lt_trichotomy m n with t|t|t
  · exact (disjoint_left.mp (P.disjoint t) u v).elim
  · exact t
  exact (disjoint_left.mp (P.disjoint t) v u).elim

theorem unique (x : X) : ∃! n, x ∈ P.layer n := by
  have w := P.ends x
  have e := Nat.find_spec w
  have u : Nat.find w ≠ 0 := by
    intro eq
    rw [eq,P.first] at e
    exact e (mem_univ _)
  obtain ⟨n,t⟩ := Nat.exists_eq_succ_of_ne_zero u
  rw [t] at e
  have v : x ∈ P.level n := by_contra fun a =>
    (Nat.not_succ_le_self n) (t ▸ Nat.find_min' w a)
  exact ⟨n,⟨v,e⟩,fun _ h => P.at_most_one h ⟨v,e⟩⟩

theorem frontier (t : (P.layer m ∩ closure (P.layer n)).Nonempty) :
    n ≤ m ∧ P.layer m ⊆ closure (P.layer n) := by
  rw [P.layer_closure] at t ⊢
  obtain ⟨_,h,k⟩ := t
  have w : n ≤ m := le_of_not_gt fun v => h.2 (P.antitone v k)
  exact ⟨w,sdiff_subset.trans (P.antitone w)⟩

theorem compact (k : IsCompact K) :
    ∃ (n : ℕ) (U : Opens X), K ⊆ U ∧ ∀ m ≥ n, Disjoint (P.level m) (U : Set X) := by
  have u : Monotone (fun n => (P.level n)ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr (P.antitone h)
  have w : K ⊆ ⋃ n, (P.level n)ᶜ := fun x _ => mem_iUnion.mpr (P.ends x)
  obtain ⟨n,e⟩ := k.elim_directed_cover _ (fun n => (P.analytic n).closed.isOpen_compl)
    w u.directed_le
  exact ⟨n,⟨_,(P.analytic n).closed.isOpen_compl⟩,e,fun m h =>
    disjoint_left.mpr fun _ a b => b (P.antitone h a)⟩

theorem locallyFinite : LocallyFinite P.layer := by
  intro x
  obtain ⟨n,U,i,t⟩ := P.compact (isCompact_singleton (x := x))
  refine ⟨U,U.isOpen.mem_nhds (i (mem_singleton x)),(Set.finite_Iio n).subset ?_⟩
  rintro m ⟨_,a,b⟩
  exact lt_of_not_ge fun h => disjoint_left.mp (t m h) a.1 b
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
