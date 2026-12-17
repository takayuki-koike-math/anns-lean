module

public import ANNS.ChapterIII.CommonDensities

/-! # ANNS III.1.6. Linear operations and uniqueness of locally integrable densities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

namespace Represents

variable {S T : Test U → ℂ}

theorem zero (U : Opens (H n)) (μ : Measure (H n)) : Represents U μ 0 0 :=
  ⟨locallyIntegrableOn_zero,fun φ ↦ by simp⟩

theorem add (hs : Represents U μ S f) (ht : Represents U μ T g) :
    Represents U μ (S+T) (f+g) := by
  refine ⟨hs.loc.add ht.loc, fun φ ↦ ?_⟩
  simp only [Pi.add_apply,add_mul,hs.test,ht.test]
  exact (integral_add (regular_integrable μ hs.loc φ) (regular_integrable μ ht.loc φ)).symm

theorem smul (hs : Represents U μ S f) (c : ℂ) : Represents U μ (c • S) (c • f) := by
  refine ⟨hs.loc.smul c, fun φ ↦ ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,hs.test,mul_assoc,integral_const_mul]

theorem sub (hs : Represents U μ S f) (ht : Represents U μ T g) :
    Represents U μ (S-T) (f-g) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using hs.add (ht.smul (-1))

theorem sum {ι : Type} {a : ι → Test U → ℂ} {b : ι → H n → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Represents U μ (a i) (b i)) :
    Represents U μ (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero U μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem left_congr (hs : Represents U μ S f) (h : ∀ φ, T φ = S φ) :
    Represents U μ T f := (funext h : T = S) ▸ hs

theorem ae_zero (hs : Represents U μ 0 f) : f =ᵐ[μ.restrict U] 0 := by
  change ∀ᵐ x ∂μ.restrict U, f x = 0
  rw [ae_restrict_iff' U.isOpen.measurableSet]
  apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hs.loc
  intro g hg hk hu
  let ψ : TestFunction U ℝ ⊤ := ⟨g,hg,hk,hu⟩
  let φ : Test U := TestFunction.postcompCLM Complex.ofRealCLM ψ
  have he : (fun x ↦ g x • f x) = fun x ↦ f x * φ x := by
    funext y
    rw [Complex.real_smul,mul_comm]
    rfl
  rw [he,← hs.test]
  rfl

theorem unique (hs : Represents U μ S f) (ht : Represents U μ S g) : f =ᵐ[μ.restrict U] g := by
  have h := hs.sub ht
  rw [sub_self] at h
  filter_upwards [h.ae_zero] with x hx
  exact sub_eq_zero.mp hx

end Represents
end ANNS.ChapterIII.Bidegree.MeasureCoefficients
