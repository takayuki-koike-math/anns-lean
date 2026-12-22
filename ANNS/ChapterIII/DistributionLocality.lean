module

public import ANNS.ChapterIII.DistributionPasting

/-! # ANNS III.2.114. Arbitrary open covers and local equality of distributions -/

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

theorem restrict_value (h : V ≤ Ω) (S : Current Ω) (φ : Test Ω) (hs : tsupport φ ⊆ V) :
    restrictScalar h S (changeOpen φ hs) = S φ := by
  change S (TestFunction.monoCLM ℂ (changeOpen φ hs)) = _
  apply congrArg S
  exact TestFunction.ext fun z ↦ congrFun (extend_eq h _) z

theorem matches_of_res (ht : ∀ i j,restrictScalar (inf_le_left (b := W j)) (T i) =
    restrictScalar (inf_le_right (a := W i)) (T j)) : Matches T := by
  intro i j φ ψ e
  have hs : tsupport φ ⊆ (W i ⊓ W j : Opens (H n)) :=
    fun x hx ↦ ⟨φ.tsupport_subset hx,ψ.tsupport_subset (by rwa [← e])⟩
  rw [← restrict_value inf_le_left _ _ hs,ht i j]
  change T j (TestFunction.monoCLM ℂ (changeOpen φ hs)) = T j ψ
  apply congrArg (T j)
  apply TestFunction.ext
  intro z
  rw [extend_eq (show W i ⊓ W j ≤ W j from inf_le_right)]
  exact congrFun e z

theorem restrict_ext (hw : ∀ j,W j ≤ Ω) (hc : (Ω : Set (H n)) ⊆ ⋃ j,(W j : Set (H n)))
    {S S' : Current Ω} (h : ∀ j,restrictScalar (hw j) S = restrictScalar (hw j) S') : S = S' := by
  apply paste_unique hc
  intro j φ hs
  rw [← restrict_value (hw j) S φ hs,h j,restrict_value]

theorem paste_exists (hw : ∀ j,W j ≤ Ω) (hc : (Ω : Set (H n)) ⊆ ⋃ j,(W j : Set (H n)))
    (ht : ∀ i j,restrictScalar (inf_le_left (b := W j)) (T i) =
      restrictScalar (inf_le_right (a := W i)) (T j)) :
    ∃! S : Current Ω,∀ j,restrictScalar (hw j) S = T j := by
  have he (j : ι) : restrictScalar (hw j) (paste hc (matches_of_res ht)) = T j := by
    apply ContinuousLinearMap.ext
    intro φ
    exact paste_agrees hc (matches_of_res ht) j (TestFunction.monoCLM ℂ φ) φ (subset_univ _)
      (extend_eq (hw j) φ)
  exact ⟨_,he,fun _ hs ↦ restrict_ext hw hc (fun j ↦ (hs j).trans (he j).symm)⟩

theorem local_ext {S S' : Current Ω}
    (h : ∀ x ∈ Ω,∃ V : Opens (H n),x ∈ V ∧ ∃ i : V ≤ Ω,restrictScalar i S = restrictScalar i S') :
    S = S' := by
  choose V hv hi he using fun x : Ω ↦ h x x.property
  exact restrict_ext hi (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hv _⟩) he

end Patching

end ANNS.ChapterIII.LocalDolbeault
