module

public import ANNS.ChapterIII.TestInclusion
public import ANNS.ChapterI.VectorTestFunctionTopology

/-! # ANNS III.1, p.373. Smooth weighted substitution preserves test functions continuously -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

open MeasureTheory

namespace Transport

def raw (U : Opens (H n)) (F : H n → H m) (g : H n → ℂ) (φ : Test V) : H n → ℂ :=
  (U : Set (H n)).indicator fun y ↦ g y * φ (F y)

variable {g : H n → ℂ}

theorem raw_apply (g : H n → ℂ) (φ : Test V) (hx : x ∈ U) :
    raw U F g φ x = g x * φ (F x) := indicator_of_mem hx _

theorem raw_support (h : Biholomorphic F G U V) (g : H n → ℂ) (φ : Test V) :
    tsupport (raw U F g φ) ⊆ G '' tsupport φ := by
  apply closure_minimal
  · intro y hy
    by_contra hn
    apply hy
    by_cases hu : y ∈ U
    · have he : F y ∉ tsupport φ := fun hφ ↦ hn ⟨F y,hφ,h.left hu⟩
      rw [raw_apply _ _ hu,image_eq_zero_of_notMem_tsupport he,mul_zero]
    · exact indicator_of_notMem hu _
  · exact (φ.hasCompactSupport.image_of_continuousOn
      (h.backward.continuousOn.mono φ.tsupport_subset)).isClosed

theorem raw_subset (h : Biholomorphic F G U V) (g : H n → ℂ) (φ : Test V) :
    tsupport (raw U F g φ) ⊆ U := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := raw_support h g φ hy
  exact h.invMap (φ.tsupport_subset hz)

theorem raw_smooth (h : Biholomorphic F G U V) (hg : ContDiffOn ℝ ∞ g U) (φ : Test V) :
    ContDiff ℝ ∞ (raw U F g φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ U
  · have hf := ((from_chart h).smooth.contDiffAt (U.isOpen.mem_nhds hy))
    apply ((hg.contDiffAt (U.isOpen.mem_nhds hy)).mul
      (φ.contDiff.contDiffAt.comp y hf)).congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hy] with z hz using raw_apply g φ hz
  · have hz : y ∉ tsupport (raw U F g φ) := fun ht ↦ hy (raw_subset h g φ ht)
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

def testLM (h : Biholomorphic F G U V) (hg : ContDiffOn ℝ ∞ g U) : Test V →ₗ[ℂ] Test U where
  toFun φ := ⟨raw U F g φ,raw_smooth h hg φ,
    (φ.hasCompactSupport.image_of_continuousOn
      (h.backward.continuousOn.mono φ.tsupport_subset)).of_isClosed_subset
        (isClosed_tsupport _) (raw_support h g φ),raw_subset h g φ⟩
  map_add' φ ψ := by
    apply test_ext
    intro y hy
    change raw U F g (φ+ψ) y = raw U F g φ y + raw U F g ψ y
    simp only [raw_apply _ _ hy]
    exact mul_add (g y) (φ (F y)) (ψ (F y))
  map_smul' c φ := by
    apply test_ext
    intro y hy
    change raw U F g (c • φ) y = c * raw U F g φ y
    simp only [raw_apply _ _ hy]
    exact mul_left_comm (g y) c (φ (F y))

theorem testLM_apply (h : Biholomorphic F G U V) (hg : ContDiffOn ℝ ∞ g U)
    (φ : Test V) (hx : x ∈ U) : testLM h hg φ x = g x * φ (F x) :=
  raw_apply _ _ hx

theorem testLM_continuous (h : Biholomorphic F G U V) (hg : ContDiffOn ℝ ∞ g U) :
    Continuous (testLM h hg) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · intro K hK
    refine ⟨⟨G '' K,K.isCompact.image_of_continuousOn (h.backward.continuousOn.mono hK)⟩,?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact h.invMap (hK hy)
    · intro φ
      exact (raw_support h g (TestFunction.ofSupportedIn hK φ)).trans (image_mono φ.tsupport_subset)
  · intro K hK y
    by_cases hy : y ∈ U
    · simp only [testLM_apply h hg _ hy]
      exact continuous_const.mul (continuous_eval_const (F y))
    · simp only [TestFunction.zero_on_compl _ hy]
      exact continuous_const

def testCLM (h : Biholomorphic F G U V) (hg : ContDiffOn ℝ ∞ g U) : Test V →L[ℂ] Test U :=
  ⟨testLM h hg,testLM_continuous h hg⟩

theorem testCLM_apply (h : Biholomorphic F G U V) (hg : ContDiffOn ℝ ∞ g U)
    (φ : Test V) (hx : x ∈ U) : testCLM h hg φ x = g x * φ (F x) :=
  testLM_apply h hg φ hx

end Transport
end ANNS.ChapterIII.Bidegree
