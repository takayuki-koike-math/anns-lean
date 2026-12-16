module

public import Oka.CutKernel

/-! Holomorphic convexity of affine space times a disc. Closed analytic graphs in this cylinder admit extensions by the Stein extension theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Cartan Metric
variable {I : Type} [Fintype I] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]



def tube (V : Type) [TopologicalSpace V] : Opens (V × ℂ) :=
  ⟨{z | ‖z.2‖ < 1},isOpen_lt continuous_snd.norm continuous_const⟩

theorem tube_convex (I : Type) [Fintype I] :
    HolomorphicallyConvex ((I → ℂ) × ℂ) (tube (I → ℂ)) := by
  let D := tube (I → ℂ)
  intro K hK
  have bounds : ∃ R r : ℝ, 0 ≤ R ∧ r < 1 ∧ ∀ x ∈ K, ‖x.val.1‖ ≤ R ∧ ‖x.val.2‖ ≤ r := by
    by_cases h : K.Nonempty
    · obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn h
        (continuous_fst.comp continuous_subtypeVal).norm.continuousOn
      obtain ⟨y,_,hy⟩ := hK.exists_isMaxOn h
        (continuous_snd.comp continuous_subtypeVal).norm.continuousOn
      exact ⟨_,_,norm_nonneg _,y.property,fun z hz => ⟨hx hz,hy hz⟩⟩
    exact ⟨0,0,le_rfl,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨R,r,hR,hr,hb⟩ := bounds
  let S := closedBall (0 : I → ℂ) R ×ˢ closedBall (0 : ℂ) r
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hs' : IsCompact ((Subtype.val : D → _) ⁻¹' S) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_iff.mpr]
    · exact hs
    intro x hx
    have h : ‖x.2‖ ≤ r := by simpa using hx.2
    exact ⟨⟨x,h.trans_lt hr⟩,rfl⟩
  apply hs'.of_isClosed_subset
  · rw [← hull_eq]
    exact Functions.hull_closed _ _
  intro x hx
  constructor
  · rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
    intro i
    apply hx (fun z => z.1 i) (contMDiffOn_iff_contDiffOn.mpr (by fun_prop)) R
    exact fun p hp => (pi_norm_le_iff_of_nonneg hR).mp (hb p hp).1 i
  · rw [mem_closedBall,dist_zero_right]
    exact hx Prod.snd (contMDiffOn_iff_contDiffOn.mpr (by fun_prop)) r (fun p hp => (hb p hp).2)

def graphSet (S : Set V) (f : V → ℂ) : Set (V × ℂ) :=
  {x | x.1 ∈ S ∧ f x.1 = x.2 ∧ ‖x.2‖ < 1}

theorem graph_analytic {S : Set V} {f : V → ℂ} {z : V × ℂ} (hz : z ∈ tube V)
    (ha : Second.AnalyticSetAt S z.1) (hf : AnalyticAt ℂ f z.1) :
    Second.AnalyticSetAt (graphSet S f) z := by
  obtain ⟨n,g,hg,he⟩ := ha
  let u : Option (Fin n) → V × ℂ → ℂ
    | none => fun x => f x.1 - x.2
    | some i => fun x => g i x.1
  apply join_equations u
  · rintro (_|i)
    · exact (hf.comp analyticAt_fst).sub analyticAt_snd
    · exact (hg i).comp analyticAt_fst
  filter_upwards [(continuous_fst.tendsto z).eventually he,(tube V).isOpen.mem_nhds hz]
    with x hx h
  exact ⟨fun h' => by
    rintro (_|i)
    · exact sub_eq_zero.mpr h'.2.1
    · exact hx.mp h'.1 i,
    fun k => ⟨hx.mpr (fun i => k (some i)),sub_eq_zero.mp (k none),h⟩⟩

end Oka.Grauert.Cut
