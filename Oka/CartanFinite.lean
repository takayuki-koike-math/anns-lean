module

public import Oka.CartanB
public import Oka.FiniteCohomology
public import Oka.FiniteGrauert

/-! Cartan B intrinsically on a closed analytic subspace of a polydisc, and on any reduced
analytic set finite over the polydisc. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open AnalyticSheaf Second FiniteMap Intrinsic
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {D : Opens V} {R : Axes V} {S : Set V} {π : W → V} {Z : Set W}


/-- The finite mapping theorem transfers Cartan B to the source. -/
theorem finite_theoremB (E : Exhaustion R D) (h : FiniteOn π Z D)
    {M : SheafOfModules.{0} (structureOn W Z)} (hM : Coherent (structureOn W Z) M)
    {q : ℕ} (hq : 0 < q) : Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  cases q with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ n =>
    apply finite_vanish h.finiteOver n
    have hv := theoremB E (h.coherent hM) hq
    exact hv

omit [FiniteDimensional ℂ V] in
theorem finite_inclusion (hs : S ⊆ D) (hc : IsClosed {z : D | z.val ∈ S})
    (ha : ∀ x ∈ S, AnalyticSetAt S x) : FiniteOn id S D := by
  refine ⟨hs,?_,fun p _ => (Set.finite_singleton p).subset (fun _ h => h.2),
    ha,fun x _ => ⟨id,analyticAt_id,Eventually.of_forall (fun _ _ => rfl)⟩⟩
  let i := fun z : S => (⟨z.val,hs z.property⟩ : D)
  have hi : Topology.IsEmbedding i :=
    (Topology.IsEmbedding.of_comp_iff
      (g := (Subtype.val : D → V)) Topology.IsEmbedding.subtypeVal).mp
      (Topology.IsEmbedding.subtypeVal (p := fun z => z ∈ S))
  have he : Set.range i = {z : D | z.val ∈ S} := by
    ext z
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun h => ⟨⟨z.val,h⟩,rfl⟩⟩
  exact (show Topology.IsClosedEmbedding i from ⟨hi,he.symm ▸ hc⟩).isProperMap

theorem subspace_theoremB (E : Exhaustion R D) (hs : S ⊆ D)
    (ha : ∀ x ∈ D, AnalyticSetAt S x)
    {M : SheafOfModules.{0} (structureOn V S)} (hM : Coherent (structureOn V S) M)
    {q : ℕ} (hq : 0 < q) : Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  have hc : IsClosed {z : D | z.val ∈ S} := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have ht : Tendsto (Subtype.val : D → V) (𝓝 x) (𝓝 x.val) :=
      continuous_subtypeVal.continuousAt
    exact ht.eventually (Third.analytic_away (ha _ x.property) hx)
  exact finite_theoremB E (finite_inclusion hs hc (fun x hx => ha x (hs hx))) hM hq

theorem closed_subspace_theoremB (E : Exhaustion R D) {T : Set D} (hc : IsClosed T)
    (ha : LocallyAnalytic (E := V) D T)
    {M : SheafOfModules.{0} (structureOn V (ambientSubset D T))}
    (hM : Coherent (structureOn V (ambientSubset D T)) M)
    {q : ℕ} (hq : 0 < q) : Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  apply subspace_theoremB E _ _ hM hq
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · exact fun x hx => analytic_in_chart D T hc ha ⟨x,hx⟩

variable {ι : Type} [Fintype ι] {c : ι → ℂ} {r : ι → ℝ}

theorem polydisc_subspace_theoremB {S : Set (ι → ℂ)} (hs : S ⊆ polydisc c r)
    (ha : ∀ p ∈ polydisc c r, AnalyticSetAt S p)
    {M : SheafOfModules.{0} (structureOn (ι → ℂ) S)}
    (hM : Coherent (structureOn (ι → ℂ) S) M)
    {q : ℕ} (hq : 0 < q) : Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  subspace_theoremB (polyExhaustion _ _ _) hs ha hM hq

theorem weak_vanishing (E : Exhaustion R D) (hs : S ⊆ D)
    (ha : ∀ x ∈ D, AnalyticSetAt S x) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj (weakHolomorphic V S)).H q) :=
  subspace_theoremB E hs ha (oka_third_flat V S (fun x hx => ha x (hs hx))) hq

end Oka.Cartan
