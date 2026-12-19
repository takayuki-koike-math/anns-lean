module

public import ANNS.ChapterIII.PullAdjoint
public import ANNS.ChapterIII.DualMetricMatrix
public import ANNS.ChapterIII.TypedPairStar

/-! # ANNS III.2.105. Hodge operator for an arbitrary positive Hermitian form, with the volume of (140) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

variable {A B J : Mat n}

def metricGram (A : Mat n) (v w : Alg n) : ℂ := gram (back (Aᵀ)⁻¹ v) w

def metricHodge (A : Mat n) : Module.End ℂ (Alg n) :=
  A.det • ((hodge n).comp (back (Aᵀ)⁻¹).toLinearMap)

theorem metricHodge_apply (A : Mat n) (v : Alg n) :
    metricHodge A v = A.det • hodge n (back (Aᵀ)⁻¹ v) := rfl

theorem metricHodge_pair (A : Mat n) (v w : Alg n) :
    density n (metricHodge A v * barAlg n w) = A.det * metricGram A v w := by
  rw [metricHodge_apply,smul_mul_assoc,map_smul,hodge_pair,smul_eq_mul,metricGram]

theorem metricHodge_wedge (A : Mat n) (hv : ofType p q v) (hw : ofType p q w) :
    metricHodge A v * barAlg n w = metricGram A v w • (A.det • volume n) := by
  rw [metricHodge_apply,smul_mul_assoc,star_wedge (back_type _ hv) hw,smul_comm,metricGram]

theorem metricHodge_type (A : Mat n) (hv : ofType p q v) :
    ofType (n-q) (n-p) (metricHodge A v) :=
  type_smul _ (hodge_type (back_type _ hv))

theorem normal_gram (e : pull A B = 1) (v w : Alg n) :
    metricGram A v w = gram (back B v) (back B w) := by
  rw [metricGram,← adjoint_product e,← back_mul]
  exact (adjoint_back B).symm _ _

theorem normal_star (e : pull A B = 1) (v : Alg n) :
    back B (metricHodge A v) = hodge n (back B v) := by
  apply hodge_unique
  intro w
  obtain ⟨t,rfl⟩ := back_surjective (isUnit_of_pull_one e) w
  rw [← back_bar,← map_mul,density_back,metricHodge_pair,← mul_assoc,det_normal e,one_mul,
    normal_gram e]

theorem metricGram_one (v w : Alg n) : metricGram 1 v w = gram v w := by
  simp [metricGram,back_one]

theorem metricHodge_one (v : Alg n) : metricHodge 1 v = hodge n v := by
  simp [metricHodge_apply,back_one]

theorem metricGram_pos (ha : A.PosDef) (hv : v ≠ 0) : 0 < metricGram A v v := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  rw [normal_gram e]
  exact gram_pos (fun h ↦ hv (back_injective hb (h.trans (map_zero _).symm)))

theorem metricGram_symm (ha : A.PosDef) (v w : Alg n) :
    metricGram A v w = conj (metricGram A w v) := by
  obtain ⟨B,_,e⟩ := formula_97 ha
  rw [normal_gram e,normal_gram e,gram_symm]

theorem metricHodge_square (ha : A.PosDef) (hv : ofType p q v) :
    metricHodge A (metricHodge A v) = (-1:ℂ)^(p+q) • v := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  apply back_injective hb
  rw [normal_star e,normal_star e,hodge_square (back_type _ hv),map_smul]

end ANNS.ChapterIII.Bidegree.FiberHodge
