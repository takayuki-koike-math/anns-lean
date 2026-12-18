module

public import Oka.AnalyticFiltrationCompatible
public import Oka.AnalyticFiltrationConnected
public import Oka.AnalyticDimensionDenseParts

/-! Connected dense pieces of the irreducible components of each level. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 245000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable (P : AnalyticFiltration X)

abbrev Index := Σ n : ℕ, components X.A (P.level n)

def piece (i : P.Index) : Set X := i.2.val \ P.level (i.1+1)

theorem piece_le (i : P.Index) : P.piece i ⊆ P.layer i.1 :=
  fun _ w => ⟨i.2.property.1.2.2 w.1,w.2⟩

theorem closure_piece (i : P.Index) : closure (P.piece i) = i.2.val :=
  dense_on_component X.atlas (P.analytic i.1) (K := (P.level (i.1+1))ᶜ)
    (P.full i.1) i.2.property

theorem piece_connected (i : P.Index) : _root_.IsConnected (P.piece i) := by
  apply connected i.2.property.1.1 i.2.property.1.2.1 (P.analytic (i.1+1))
  intro k
  have e : P.piece i = ∅ := eq_empty_of_forall_notMem fun _ t => t.2 (k t.1)
  have w := P.closure_piece i
  rw [e,closure_empty] at w
  exact i.2.property.1.2.1.1.ne_empty w.symm

theorem piece_locallyClosed (i : P.Index) : IsLocallyClosed (P.piece i) :=
  ⟨_,_,(P.analytic (i.1+1)).closed.isOpen_compl,i.2.property.1.1.closed,by
    ext x
    exact and_comm⟩

theorem piece_cover (x : X) : ∃ i : P.Index, x ∈ P.piece i := by
  obtain ⟨n,⟨w,k⟩,_⟩ := P.unique x
  rw [← AnalyticSets.cover X.atlas (P.analytic n)] at w
  obtain ⟨E,p,t⟩ := w
  exact ⟨⟨n,E,p⟩,t,k⟩

theorem Adapted.constant {P : AnalyticFiltration X} (s : P.Adapted H) (i : P.Index)
    {x y : X} (h : x ∈ P.piece i) (k : y ∈ P.piece i) : H x = H y :=
  constant_on i.2.property.1.1 i.2.property.1.2.1 (P.analytic (i.1+1))
    (fun _ w => (s _ _ (P.piece_le i w)).mono fun _ a b => a (P.piece_le i b).1) h k
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
