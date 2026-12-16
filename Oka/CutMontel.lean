module

public import Oka.CutFunctions

/-! Compactness of restriction for the compact-open Fréchet spaces of functions. No Stein hypothesis is needed here. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)



theorem hol_ball (U : Opens X) :
    let _ := (hol sm U).metric
    IsCompact {a : Coeff A.R U | ∀ x : U, ‖A.ev x a‖ ≤ 1} := by
  let _ := (hol sm U).metric
  let c := (sm U).some
  let _ : CompactSpace (ballSet A U) := isCompact_iff_compactSpace.mp (Montel.compact c)
  choose f hf using fun x : ballSet A U => (show ∃ a, value A U a = x.val from x.property.1)
  have h : Continuous f := by
    apply (hol_emb sm U).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro K
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hx := uniform c K.isCompact (subset_closure x.property) (half_pos he)
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually hx] with y hy
    apply lt_of_le_of_lt _ (half_lt_self he)
    rw [dist_comm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (half_pos he).le).mpr
    intro p
    change ‖value A U (f x) p.val - value A U (f y) p.val‖ ≤ _
    rw [hf,hf,← dist_eq_norm]
    exact (hy (subset_closure y.property) p.val p.property).le
  have e : {a : Coeff A.R U | ∀ x : U, ‖A.ev x a‖ ≤ 1} = range f := by
    ext a
    constructor
    · intro ha
      let x : ballSet A U := ⟨value A U a,⟨a,rfl⟩,ha⟩
      exact ⟨x,A.ext fun y => congrFun (hf x) y⟩
    · rintro ⟨x,rfl⟩ y
      change ‖value A U (f x) y‖ ≤ 1
      rw [hf]
      exact x.property.2 y
  rw [e]
  exact isCompact_range h

theorem hol_compact (k : L ≤ U) (K : Compacts U) (hk : Inside k K) :
    CompactMap (hol sm U) (hol sm L) (ρ A.R k) := by
  let _ := (hol sm U).metric
  let _ := (hol sm L).metric
  refine ⟨_,hol_ball sm L,?_⟩
  have e : ∀ᶠ a : Coeff A.R U in 𝓝 0, ‖samples A U a K‖ < 1 :=
    ((isOpen_lt ((continuous_apply K).comp (hol_emb sm U).continuous).norm
      continuous_const).mem_nhds (by simp))
  filter_upwards [e] with a ha x
  rw [A.res]
  exact (ContinuousMap.norm_coe_le_norm (samples A U a K) ⟨_,hk x⟩).trans ha.le

theorem hol_montel : (structureTopology sm).MontelRestriction := by
  intro U L k _ _ hc hs
  let i : closure (L : Set X) → U := fun x => ⟨x.val,hs x.property⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  let _ : CompactSpace (closure (L : Set X)) := isCompact_iff_compactSpace.mp hc
  exact hol_compact sm k ⟨_,isCompact_range hi⟩ fun x => ⟨⟨x.val,subset_closure x.property⟩,rfl⟩

def holBase (d : (structureTopology sm).GraphDivision) : Base sm where
  H := holScalars sm
  compact k _ _ := hol_compact sm k
  graph := by
    intro U h s
    refine d (edgeLe U s) h (coord U s) ?_
    intro x
    change (_ ∧ ‖A.val s x.val‖ < 1) ↔ ‖A.ev x (ρ A.R _ s)‖ < 1
    rw [A.res]
    exact and_iff_right x.property

end Oka.Grauert.Cut
