module

public import Oka.GrauertLocalTopology

/-! Every compact subset of an analytic space admits a second countable open neighbourhood. The construction includes the empty compactum. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}

theorem countable_inside {U D : Opens X} (i : D ≤ U) [SecondCountableTopology U] :
    SecondCountableTopology D :=
  (Topology.IsEmbedding.inclusion (show (D : Set X) ⊆ U from i)).secondCountableTopology

theorem countable_subtype {U D : Opens X} [SecondCountableTopology U] :
    SecondCountableTopology (Open.down D U) := by
  let v : Open.down D U → U := fun x => ⟨x.val.val,x.property⟩
  have t : Topology.IsEmbedding v := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change Topology.IsEmbedding ((Subtype.val : D → X) ∘ (Subtype.val : Open.down D U → D))
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  exact t.secondCountableTopology

theorem countable_union {ι : Type} [Countable ι] (P : ι → Opens X)
    [∀ i, SecondCountableTopology (P i)] : SecondCountableTopology (⨆ i, P i : Opens X) := by
  let U := ⨆ i, P i
  let V (i : ι) : Set U := Open.down U (P i)
  let _ : ∀ i, SecondCountableTopology (V i) :=
    fun i => countable_subtype (D := U) (U := P i)
  apply secondCountableTopology_of_countable_cover (U := V)
    (fun i => (Open.down U (P i)).isOpen)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,h⟩ := (Opens.mem_iSup.mp x.property)
  exact Set.mem_iUnion.mpr ⟨i,h⟩

theorem Atlas.countable_compact (a : Atlas A) {K : Set X} (c : IsCompact K) :
    ∃ U : Opens X, K ⊆ U ∧ SecondCountableTopology U := by
  choose P h k using a.countable_near
  obtain ⟨s,b⟩ := c.elim_finite_subcover (fun x => (P x : Set X))
    (fun x => (P x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,h x⟩)
  let Q := fun i : s => P i.val
  let _ : ∀ i, SecondCountableTopology (Q i) := fun i => k i.val
  refine ⟨⨆ i, Q i,?_,countable_union Q⟩
  intro x hx
  obtain ⟨i,hi,u⟩ := Set.mem_iUnion₂.mp (b hx)
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,u⟩

theorem Atlas.countable_basis (a : Atlas A) (x : X) (D : Opens X) (h : x ∈ D) :
    ∃ V : Opens X, V ≤ D ∧ x ∈ V ∧ SecondCountableTopology V := by
  obtain ⟨U,k,l⟩ := a.countable_near x
  exact ⟨D ⊓ U,inf_le_left,⟨h,k⟩,countable_inside (U := U) inf_le_right⟩
end Oka.Grauert
