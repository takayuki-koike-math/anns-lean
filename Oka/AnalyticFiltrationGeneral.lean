module

public import Oka.AnalyticFiltrationEquivalent
public import Oka.ConstructibleQuantifiers

/-! Generic conditions on reduced closed subspaces, including finite families of such conditions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {R P : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}

def General (X : AnalyticSpace) (R : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop) : Prop :=
  ∀ (Z : AnalyticSpace) (i : Z ⟶ X), ClosedImmersion i →
    (∀ z : Z, IsReduced (Z.LocalRing z)) →
    ∃ F, AnalyticSubset Z.A F ∧ Dense Fᶜ ∧ ∀ z ∉ F, R Z i z

theorem General.mono (s : General X R) (w : ∀ Z i z, R Z i z → P Z i z) : General X P := by
  intro Z i c t
  obtain ⟨F,a,d,e⟩ := s Z i c t
  exact ⟨F,a,d,fun z h => w Z i z (e z h)⟩

theorem General.and (s : General X R) (t : General X P) :
    General X (fun Z i z => R Z i z ∧ P Z i z) := by
  intro Z i c k
  obtain ⟨F,a,d,e⟩ := s Z i c k
  obtain ⟨L,b,g,h⟩ := t Z i c k
  refine ⟨F ∪ L,AnalyticSets.union a b,?_,fun z u =>
    ⟨e z (fun w => u (.inl w)),h z (fun w => u (.inr w))⟩⟩
  rw [compl_union]
  exact d.inter_of_isOpen_left g a.closed.isOpen_compl

theorem General.finite {ι : Type} {D : Set ι} (a : D.Finite)
    {G : ι → (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}
    (s : ∀ u ∈ D, General X (G u)) : General X (fun Z i z => ∀ u ∈ D, G u Z i z) := by
  induction D, a using Set.Finite.induction_on with
  | empty =>
    intro Z i _ _
    exact ⟨∅,Z.atlas.analytic_finite Set.finite_empty,by simp,by simp⟩
  | @insert u D h k ih =>
    have w := (s u (mem_insert _ _)).and (ih (fun v t => s v (mem_insert_of_mem _ t)))
    exact w.mono fun Z i z e v m => (mem_insert_iff.mp m).elim
      (fun a => a.symm ▸ e.1) (e.2 v)

theorem General.all {ι : Type} [Finite ι]
    {G : ι → (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}
    (s : ∀ u, General X (G u)) : General X (fun Z i z => ∀ u, G u Z i z) :=
  (General.finite (G := G) (Set.finite_univ) (fun u _ => s u)).mono
    fun _ _ _ h u => h u (mem_univ _)

theorem general_constant (s : Stratified X H) :
    General X (fun _ i z => ∀ᶠ w in 𝓝 z, H (i.base w) = H (i.base z)) := by
  intro Z i _ _
  obtain ⟨F,a,_,e,t⟩ := (Stratified.preimage i s).open_piece (analytic_univ Z.A)
  rw [show (univ : Set Z) \ F = Fᶜ from Set.ext fun _ => and_iff_right trivial] at e
  exact ⟨F,a,dense_iff_closure_eq.mpr e,
    fun z h => (t z ⟨trivial,h⟩).mono fun _ j => j trivial⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
