module

public import ANNS.ChapterIII.PositiveFieldIncrement

/-! # ANNS III.2.103. A finite partition for arbitrary strongly positive fields after a small fixed perturbation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open Plurisubharmonic.Representation Set TopologicalSpace Filter
open scoped Manifold Topology ContDiff

variable {Ω : Opens (H n)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : H n → E} {ε : ℝ}

variable {P : (H n → E) → Prop}

theorem ScalarTests.perturb (h : ScalarTests Ω D P) (b : Coordinates D)
    (hF : ContDiffOn ℝ ∞ F Ω) (hD : ∀ z ∈ Ω,F z ∈ D)
    (φ : RTest Ω) (hφ : ∀ z,0 ≤ φ z) (hε : 0 < ε) :
    P ((fun z ↦ φ z • F z) + ε • (fun z ↦ φ z • b.bias)) := by
  choose V ho hx hi using b.window hF hε
  have hc : tsupport (⇑φ) ⊆ ⋃ x : Ω,V x :=
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z,φ.tsupport_subset hz⟩,hx _⟩
  obtain ⟨Q,hQ⟩ := ANNS.ChapterIII.partition_nonnegative (E := H n) φ.hasCompactSupport ho hc
  let w (i : Q.Index) := Q.weight i
  let G (i : Q.Index) (z : H n) := (φ z * w i z) • (F z + ε • b.bias)
  have hg (i) : P (G i) := by
    obtain ⟨ψ,hψ⟩ := test_piece φ _ ((contMDiff_iff_contDiff.mp (w i).contMDiff).contDiffOn)
    have hn (z) : 0 ≤ ψ z := (hψ z).symm ▸ mul_nonneg (hφ z) (hQ i z)
    have he : G i = fun z ↦ ψ z • (F z + ε • b.bias) := by
      funext z
      rw [hψ]
    rw [he]
    apply h.piece b hF hD ψ hn (Q.chart i)
    intro z hz
    rw [hψ] at hz
    exact hi (Q.chart i) z (Q.subordinate i (subset_tsupport _ (right_ne_zero_of_mul hz)))
  have he : ((fun z ↦ φ z • F z) + ε • (fun z ↦ φ z • b.bias)) = ∑ i,G i := by
    funext z
    rw [Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
    by_cases hz : φ z = 0
    · simp [G,hz]
    simp only [G,w,← Finset.sum_smul,← Finset.mul_sum,
      Q.sum_eq_one _ (subset_tsupport φ hz),mul_one]
    rw [smul_add,smul_comm ε]
  rw [he]
  exact h.sum G hg

end ANNS.ChapterIII.Bidegree.Frame
