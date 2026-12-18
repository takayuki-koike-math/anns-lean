module

public import Oka.AnalyticFiltrationConstruction
public import Oka.AnalyticFiltrationConnected

/-! Characterization of constructible functions by local constancy on the layers of an analytic filtration. -/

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

theorem first_layer (P : AnalyticFiltration X) (e : E.Nonempty) :
    ∃ n, E ⊆ P.level n ∧ ¬ E ⊆ P.level (n+1) := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨k,w⟩ := P.ends x
  have g : ∃ n, ¬ E ⊆ P.level n := ⟨k,fun h => w (h hx)⟩
  have y := Nat.find_spec g
  have l : Nat.find g ≠ 0 := by
    intro b
    rw [b,P.first] at y
    exact y (subset_univ _)
  obtain ⟨n,v⟩ := Nat.exists_eq_succ_of_ne_zero l
  rw [v] at y
  exact ⟨n,by_contra fun h => Nat.not_succ_le_self n (v ▸ Nat.find_min' g h),y⟩

variable {P : AnalyticFiltration X}

theorem Adapted.on_irreducible (s : P.Adapted H) (a : AnalyticSubset X.A E)
    (r : Irreducible X.A E) (l : E ⊆ P.level n) {x y : X} (hx : x ∈ E) (hy : y ∈ E)
    (t : x ∉ P.level (n+1)) (u : y ∉ P.level (n+1)) : H x = H y := by
  apply constant_on a r (P.analytic (n+1)) _ ⟨hx,t⟩ ⟨hy,u⟩
  intro z h
  filter_upwards [s n z ⟨l h.1,h.2⟩] with w e m
  exact e (l m.1)

theorem Adapted.stratified (s : P.Adapted H) : Constructible.Stratified X H := by
  apply Constructible.of_generic
  intro E a r
  obtain ⟨n,l,v⟩ := P.first_layer (E := E) r.1
  obtain ⟨x,hx,t⟩ := not_subset.mp v
  refine ⟨H x,E ∩ P.level (n+1),AnalyticSets.inter a (P.analytic _),
    ⟨inter_subset_left,fun h => t (h hx).2⟩,?_⟩
  exact fun _ u => s.on_irreducible a r l u.1 hx (fun b => u.2 ⟨u.1,b⟩) t

theorem stratified_iff : Constructible.Stratified X H ↔
    ∃ P : AnalyticFiltration X, P.Adapted H :=
  ⟨of_stratified,fun ⟨_,h⟩ => h.stratified⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
