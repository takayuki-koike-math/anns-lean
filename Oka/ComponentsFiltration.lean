module

public import Oka.ComponentsStable

/-! A canonical decreasing filtration by closed analytic sets. It terminates on a neighbourhood of each compact set, even without a global dimension bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {P Q : Set Y} {I : Type}
variable (G : I → Set Y) (l : LocallyFinite G) (t : ∀ i, AnalyticSubset B (G i))

def level (B : Functions Y) (E : Set Y) : ℕ → Set Y
  | 0 => E
  | n+1 => boundary G B (level B E n)

def layer (B : Functions Y) (E : Set Y) (n : ℕ) := level G B E n \ level G B E (n+1)

theorem decreasing (B : Functions Y) (E : Set Y) : Antitone (level G B E) :=
  antitone_nat_of_succ_le fun n => boundary_le G B (level G B E n)

theorem disjoint {m n : ℕ} (i : m < n) (B : Functions Y) (E : Set Y) :
    Disjoint (layer G B E m) (layer G B E n) :=
  disjoint_left.mpr fun _ h k => h.2 (decreasing G B E i k.1)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (a : AnalyticSubset B E)
include b a l t

theorem level_analytic (n : ℕ) : AnalyticSubset B (level G B E n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact boundary_analytic G l t b ih

theorem layer_closure (n : ℕ) : closure (layer G B E n) = level G B E n :=
  dense_layer G l t b (level_analytic G l t b a n)

theorem terminates (k : IsCompact K) :
    ∃ (n : ℕ) (U : Opens Y), K ⊆ U ∧ ∀ m ≥ n, Disjoint (level G B E m) (U : Set Y) := by
  obtain ⟨n,U,i,e⟩ := descending b _ (level_analytic G l t b a) (decreasing G B E) k
  refine ⟨n,U,i,fun m hm => disjoint_left.mpr ?_⟩
  intro p h hu
  have v := level_analytic G l t b a n
  obtain ⟨Z,hZ,hp⟩ := mem_sUnion.mp ((cover b v).ge (decreasing G B E hm h))
  apply proper_boundary G l t b v hZ
  apply hZ.1.2.1.identity b hZ.1.1 (boundary_analytic G l t b v) hp
  filter_upwards [U.isOpen.mem_nhds hu] with y hy h
  exact (e (n+1) (Nat.le_succ n) y hy).mpr ((e n le_rfl y hy).mp (hZ.1.2.2 h))
end Oka.Grauert.Components
