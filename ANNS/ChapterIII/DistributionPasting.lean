module

public import ANNS.ChapterIII.DistributionFinitePasting

/-! # ANNS III.2.114. Continuous gluing of distributions by the fixed support criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent
open scoped Manifold

namespace Patching

variable {ι : Type} {W : ι → Opens (H n)} {K L : Set (H n)}
    {T : ∀ j,Current (W j)} {S : Current Ω}

variable (hc : (Ω : Set (H n)) ⊆ ⋃ j,(W j : Set (H n))) (hm : Matches T)

def pasteValue (T : ∀ j,Current (W j)) (φ : Test Ω) : ℂ :=
  combine (pieces W φ.hasCompactSupport (φ.tsupport_subset.trans hc)) T Ω φ

include hm in
theorem paste_eq (P : Pieces W K) (φ : Test Ω) (hk : tsupport φ ⊆ K) :
    pasteValue hc T φ = combine P T Ω φ :=
  combine_eq _ (combine_agrees P hm) φ Subset.rfl hk

def pasteLinear (hm : Matches T) : Test Ω →ₗ[ℂ] ℂ where
  toFun := pasteValue hc T
  map_add' φ ψ := by
    let P := pieces W (φ.hasCompactSupport.union ψ.hasCompactSupport)
      ((union_subset φ.tsupport_subset ψ.tsupport_subset).trans hc)
    rw [paste_eq hc hm P (φ+ψ) (tsupport_add φ ψ),paste_eq hc hm P φ subset_union_left,
      paste_eq hc hm P ψ subset_union_right,map_add]
  map_smul' c φ := by
    let P := pieces W φ.hasCompactSupport (φ.tsupport_subset.trans hc)
    rw [paste_eq hc hm P (c • φ) (tsupport_comp_subset (g := fun t : ℂ ↦ c • t)
      (smul_zero _) φ),paste_eq hc hm P φ Subset.rfl,map_smul,RingHom.id_apply]

def paste (hm : Matches T) : Current Ω where
  toLinearMap := pasteLinear hc hm
  cont := by
    apply (TestFunction.continuous_iff_continuous_comp _).mpr
    intro K hK
    let P := pieces W K.isCompact (hK.trans hc)
    exact ((combine P T Ω).continuous.comp (TestFunction.ofSupportedInCLM ℂ hK).continuous).congr
      fun φ ↦ (paste_eq hc hm P (TestFunction.ofSupportedIn hK φ) φ.tsupport_subset).symm

theorem paste_agrees : Agrees (paste hc hm) T univ := by
  intro j φ ψ _ he
  exact combine_agrees _ hm _ φ ψ Subset.rfl he

include hc in
theorem paste_unique {S S' : Current Ω}
    (h : ∀ j,∀ φ : Test Ω, tsupport φ ⊆ W j → S φ = S' φ) : S = S' := by
  apply ContinuousLinearMap.ext
  intro φ
  let P := pieces W φ.hasCompactSupport (φ.tsupport_subset.trans hc)
  have e := reconstruct P φ Subset.rfl φ rfl
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h (P.chart i) _ (chop P Ω i φ).tsupport_subset

end Patching

end ANNS.ChapterIII.LocalDolbeault
