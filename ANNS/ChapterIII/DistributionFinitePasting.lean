module

public import ANNS.ChapterIII.DistributionCut

/-! # ANNS III.2.114. A continuous extension agreeing with each chart on a prescribed compact set -/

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

def changeOpen (φ : Test Ω) (h : tsupport φ ⊆ U) : Test U :=
  ⟨_,φ.contDiff,φ.hasCompactSupport,h⟩

def Matches (T : ∀ j,Current (W j)) : Prop := ∀ j k,∀ φ : Test (W j),∀ ψ : Test (W k),
  ⇑φ = ⇑ψ → T j φ = T k ψ

def Agrees (S : Current Ω) (T : ∀ j,Current (W j)) (K : Set (H n)) : Prop :=
  ∀ j,∀ φ : Test Ω,∀ ψ : Test (W j),tsupport φ ⊆ K → ⇑φ = ⇑ψ → S φ = T j ψ

variable (P : Pieces W K)

theorem reconstruct (φ : Test Ω) (h : tsupport φ ⊆ K) {V : Opens (H n)}
    (ψ : Test V) (e : ⇑φ = ⇑ψ) :
    (∑ i, changeOpen (chop P Ω i φ)
      ((chop_subset P i φ).trans (show tsupport φ ⊆ V by rw [e]; exact ψ.tsupport_subset))) = ψ := by
  apply TestFunction.ext
  intro z
  let ev : Test V →ₗ[ℂ] ℂ := ⟨⟨fun η ↦ η z,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  change ev (∑ i,_) = _
  rw [map_sum]
  change (∑ i,(P.weight i z : ℂ) * φ z) = ψ z
  rw [← Finset.sum_mul,← Complex.ofReal_sum,← congrFun e z]
  by_cases hz : φ z = 0
  · simp [hz]
  rw [P.sum_eq_one z (h (subset_tsupport _ hz)),Complex.ofReal_one,one_mul]

def combine (T : ∀ j,Current (W j)) (Ω : Opens (H n)) : Current Ω :=
  ∑ i,(T (P.chart i)).comp (chop P Ω i)

theorem combine_eval (φ : Test Ω) :
    combine P T Ω φ = ∑ i,T (P.chart i) (chop P Ω i φ) := by
  rw [combine,sum_apply]
  rfl

theorem combine_agrees (hm : Matches T) : Agrees (combine P T Ω) T K := by
  intro j φ ψ hs e
  have he := congrArg (T j) (reconstruct P φ hs ψ e)
  rw [map_sum] at he
  rw [combine_eval,← he]
  exact Finset.sum_congr rfl fun i _ ↦ hm _ _ _ _ rfl

theorem combine_eq (ha : Agrees S T L) (φ : Test Ω) (hk : tsupport φ ⊆ K)
    (hl : tsupport φ ⊆ L) : combine P T Ω φ = S φ := by
  have he := congrArg S (reconstruct P φ hk φ rfl)
  rw [map_sum] at he
  rw [combine_eval,← he]
  exact Finset.sum_congr rfl fun i _ ↦
    (ha _ _ _ ((chop_subset P i φ).trans hl) rfl).symm

end Patching

end ANNS.ChapterIII.LocalDolbeault
