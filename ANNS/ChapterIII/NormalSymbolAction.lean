module

public import ANNS.ChapterIII.FormCoefficientJet
public import ANNS.ChapterIII.FirstJetSymbol
public import ANNS.ChapterIII.NaturalHodgeSymbols

/-! # ANNS III.2.106. A smooth metric symbol commutes with first coefficient derivatives at a normal centre -/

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

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


variable {g : BaseMetric U}

theorem delta_operator (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    (hp : SmoothSymbol P) (s : Side) (i : Fin n) (u : Local U) :
    delta U s i 0 (operator g hp u) = P 1 (delta U s i 0 u) := by
  induction u using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add,hv,hw]
  | tmul f v =>
    apply (exteriorBasis n).repr.injective
    ext S : 1
    let l := (exteriorBasis n).coord S
    change l _ = l _
    have he : (Bidegree.component l (operator g hp (f ⊗ₜ[ℂ] v))).val =ᶠ[𝓝 (0 : H n)]
        (fun z ↦ f.val z * l (P (g.m z) v)) := by
      filter_upwards [U.isOpen.mem_nhds h] with z hz
      simp only [component_eval,operator_apply g hp _ hz,evaluate_basic,
        map_smul,smul_eq_mul]
    rw [delta_component,scalar_stationary h he (hp.jet hg v l),hg.value,
      delta_pure,map_smul,map_smul,smul_eq_mul]

theorem lower_one (v : Alg n) : lower 1 v = Λ n v := by
  rw [lower_formula,lambda_star,inverse_apply,metricHodge_one,metricHodge_one,
    metricHodge_one,metricHodge_one]
  rfl

theorem eval_hodge (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    (u : Local U) :
    evaluate U 0 (Natural.star.localOp g u) = hodge n (evaluate U 0 u) := by
  rw [Natural.local_apply _ _ _ h,hg.value]
  exact metricHodge_one _

theorem eval_lower (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    (u : Local U) :
    evaluate U 0 (Natural.down.localOp g u) = Λ n (evaluate U 0 u) := by
  rw [Natural.local_apply _ _ _ h,hg.value]
  exact lower_one _

end ANNS.ChapterIII.Bidegree.FiberHodge
