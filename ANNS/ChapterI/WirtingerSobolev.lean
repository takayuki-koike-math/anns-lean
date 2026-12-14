module

public import ANNS.ChapterI.WeakWirtinger
public import ANNS.ChapterI.LaplacianSobolev

/-! # Multidimensional weak d-bar implies first Sobolev regularity

The real basis is constructed from `1,i` in each complex coordinate. Thus
the Laplacian identity and the Sobolev gain refer to the actual coordinate
Wirtinger derivatives. The result allows arbitrary complete complex Hilbert
fibers. No regularity of the separate real derivatives is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TemperedDistribution LineDeriv MeasureTheory
open scoped SchwartzMap Laplacian

namespace ANNS.WirtingerSobolev
open WeakWirtinger

def realBasis (n : ℕ) : OrthonormalBasis ((_j : Fin n) × Fin 2) ℝ (Space n) :=
  Pi.orthonormalBasis (fun _ : Fin n ↦ Complex.orthonormalBasisOneI)

theorem realBasis_zero {n : ℕ} (j : Fin n) : realBasis n ⟨j,0⟩=realDirection j := by
  simp [realBasis,Pi.orthonormalBasis_apply,Complex.coe_orthonormalBasisOneI,realDirection]

theorem realBasis_one {n : ℕ} (j : Fin n) : realBasis n ⟨j,1⟩=imagDirection j := by
  simp [realBasis,Pi.orthonormalBasis_apply,Complex.coe_orthonormalBasisOneI,imagDirection]

variable {F : Type*} [NormedAddCommGroup F]

section normed
variable [NormedSpace ℂ F]

def dbar {n : ℕ} (j : Fin n) (u : 𝓢'(Space n,F)) : 𝓢'(Space n,F) :=
  (1/2 : ℂ) • (lineDerivOp (realDirection j) u+Complex.I • lineDerivOp (imagDirection j) u)

def del {n : ℕ} (j : Fin n) (u : 𝓢'(Space n,F)) : 𝓢'(Space n,F) :=
  (1/2 : ℂ) • (lineDerivOp (realDirection j) u-Complex.I • lineDerivOp (imagDirection j) u)

theorem lineDeriv_comm {n : ℕ} (v w : Space n) (u : 𝓢'(Space n,F)) :
    lineDerivOp v (lineDerivOp w u)=lineDerivOp w (lineDerivOp v u) := by
  simp_rw [lineDeriv_eq_fourierMultiplierCLM,map_smul]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  rw [mul_comm (fun x : Space n ↦ ((inner ℝ x w : ℝ) : ℂ))]

theorem del_dbar {n : ℕ} (j : Fin n) (u : 𝓢'(Space n,F)) :
    (4 : ℂ) • del j (dbar j u)=
      lineDerivOp (realDirection j) (lineDerivOp (realDirection j) u)+
      lineDerivOp (imagDirection j) (lineDerivOp (imagDirection j) u) := by
  simp only [del,dbar,lineDerivOp_smul,lineDerivOp_add,smul_add,smul_sub,smul_smul]
  rw [lineDeriv_comm (imagDirection j) (realDirection j)]
  module_nf
  simp [Complex.I_sq]

theorem laplacian_dbar {n : ℕ} (u : 𝓢'(Space n,F)) :
    Δ u=∑ j : Fin n,(4 : ℂ) • del j (dbar j u) := by
  rw [TemperedDistribution.laplacian_eq_sum (realBasis n),Fintype.sum_sigma]
  simp only [Fin.sum_univ_two,realBasis_zero,realBasis_one,del_dbar]

end normed

variable [InnerProductSpace ℂ F] [CompleteSpace F]

theorem sobolev_dbar {n : ℕ} {s : ℝ} {u : 𝓢'(Space n,F)}
    (h : MemSobolev s 2 u) (j : Fin n) : MemSobolev (s-1) 2 (dbar j u) :=
  (h.lineDerivOp.add (h.lineDerivOp.smul Complex.I)).smul (1/2)

theorem sobolev_del {n : ℕ} {s : ℝ} {u : 𝓢'(Space n,F)}
    (h : MemSobolev s 2 u) (j : Fin n) : MemSobolev (s-1) 2 (del j u) :=
  (h.lineDerivOp.sub (h.lineDerivOp.smul Complex.I)).smul (1/2)

theorem sobolev_sum {n : ℕ} {ι : Type*} (a : Finset ι) {s : ℝ}
    (u : ι → 𝓢'(Space n,F)) (h : ∀ i ∈ a,MemSobolev s 2 (u i)) :
    MemSobolev s 2 (∑ i ∈ a,u i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i a)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem dbar_reverse {n : ℕ} {s : ℝ} {u : 𝓢'(Space n,F)}
    (hu : MemSobolev s 2 u) (hg : ∀ j : Fin n,MemSobolev s 2 (dbar j u)) :
    MemSobolev (s+1) 2 u := by
  have hΔ : MemSobolev (s-1) 2 (Δ u) := by
    rw [laplacian_dbar]
    exact sobolev_sum Finset.univ _ (fun j _ ↦ (sobolev_del (hg j) j).smul 4)
  have h := EuclideanRegularity.laplacian_reverse (hu.mono (show s-1 ≤ s by linarith)) hΔ
  simpa only [show s-1+2=s+1 by ring] using h

theorem dbar_characterization {n : ℕ} (s : ℝ) (u : 𝓢'(Space n,F)) :
    MemSobolev (s+1) 2 u ↔ MemSobolev s 2 u ∧ ∀ j : Fin n,MemSobolev s 2 (dbar j u) := by
  constructor
  · intro h
    exact ⟨h.mono (by linarith),fun j ↦ by simpa using sobolev_dbar h j⟩
  · rintro ⟨hu,hg⟩
    exact dbar_reverse hu hg

theorem weak_dbar_l2_regular {n : ℕ} (u : Lp ℂ 2 (volume : Measure (Space n)))
    (g : Fin n → Lp ℂ 2 (volume : Measure (Space n)))
    (hg : ∀ j,(u,g j) ∈ (WeakWirtinger.dbar j).graph) :
    MemSobolev 1 2 (Lp.toTemperedDistributionCLM ℂ volume 2 u) := by
  have hu : MemSobolev 0 2 (Lp.toTemperedDistributionCLM ℂ volume 2 u) :=
    memSobolev_zero_iff.mpr ⟨u,rfl⟩
  have he (j : Fin n) : dbar j (Lp.toTemperedDistributionCLM ℂ volume 2 u)=
      Lp.toTemperedDistributionCLM ℂ volume 2 (g j) :=
    (WeakWirtinger.graph_iff j u (g j)).mp (hg j)
  have h := dbar_reverse hu (fun j ↦ by rw [he]; exact memSobolev_zero_iff.mpr ⟨g j,rfl⟩)
  simpa using h

theorem weak_dbar_l2_real_derivative {n : ℕ} (u : Lp ℂ 2 (volume : Measure (Space n)))
    (g : Fin n → Lp ℂ 2 (volume : Measure (Space n)))
    (hg : ∀ j,(u,g j) ∈ (WeakWirtinger.dbar j).graph) (v : Space n) :
    u ∈ (WeakJets.weakDerivative volume [v]).domain := by
  have h : MemSobolev 0 2 (lineDerivOp v (Lp.toTemperedDistributionCLM ℂ volume 2 u)) := by
    simpa using (weak_dbar_l2_regular u g hg).lineDerivOp (m := v)
  obtain ⟨f,hf⟩ := memSobolev_zero_iff.mp h
  rw [WeakJets.weakDerivative_domain]
  exact ⟨f,hf⟩

end ANNS.WirtingerSobolev
