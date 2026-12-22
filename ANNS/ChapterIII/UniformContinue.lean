module

public import ANNS.ChapterIII.UniformPeriods

/-! # ANNS III.2.176. Gluing local primitives modulo additive constants. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.FiberExpansion.CechOne
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry.HolBundle.Presentation.Hodge.DeRham
namespace Continuation

variable {M : TopCat.{0}} {ι : Type} {O : ι → Opens M} {u : ι → M → ℂ}

def value (v : A (GX M ℂ) O 0) (i : ι) (x : O i) : ℂ :=
  (point (GX M ℂ).obj O v i le_rfl).val x

theorem values (h : Compatible O u) {v : A (GX M ℂ) O 0}
    (hv : d (GX M ℂ) O 0 v = pairs (GX M ℂ) O (pairsOf h))
    (i j : ι) (x : M) (hi : x ∈ O i) (hj : x ∈ O j) :
    u i x - value v i ⟨x,hi⟩ = u j x - value v j ⟨x,hj⟩ := by
  have he := delta_zero (GX M ℂ).obj O v i j
    (show O i ⊓ O j ≤ O i from inf_le_left) inf_le_right
  change coboundary (GX M ℂ).obj O 0 v = _ at hv
  rw [hv,pairs_apply] at he
  have eq : u j x - u i x = value v j ⟨x,hj⟩ - value v i ⟨x,hi⟩ :=
    congrArg (fun y : S (GX M ℂ).obj (O i ⊓ O j) => y.val ⟨x,hi,hj⟩) he
  linear_combination -eq

theorem glue [SimplyConnectedSpace M] [T2Space M] [ParacompactSpace M]
    (hc : LocallyContractibleSpace M) (ho : iSup O = ⊤) (h : Compatible O u) :
    ∃ K : M → ℂ,∀ i x,x ∈ O i → ∃ c : ℂ, K =ᶠ[𝓝 x] fun y => u i y - c := by
  have ha (x : M) : ∃ i,x ∈ O i :=
    TopologicalSpace.Opens.mem_iSup.mp (show x ∈ iSup O by rw [ho]; exact trivial)
  choose a ha using ha
  obtain ⟨v,hv⟩ := exact_edge hc ho _ (pairs_closed h)
  refine ⟨fun y => u (a y) y - value v (a y) ⟨y,ha y⟩, fun i x hx =>
    ⟨value v i ⟨x,hx⟩,?_⟩⟩
  have hl : IsLocallyConstant (value v i) := (point (GX M ℂ).obj O v i le_rfl).property
  have hm := hl.eventually_eq ⟨x,hx⟩
  rw [nhds_subtype,Filter.eventually_comap] at hm
  filter_upwards [(O i).isOpen.mem_nhds hx,hm] with y hy hq
  exact (values _ hv (a y) i y (ha y) hy).trans
    (congrArg (u i y - ·) (hq (⟨y,hy⟩ : O i) rfl))

end Continuation

end ANNS.ChapterIII.Uniformization
