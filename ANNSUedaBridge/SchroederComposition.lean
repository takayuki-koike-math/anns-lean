module

public import ANNSUedaBridge.SchroederPartitions

/-! # ANNS III.3.10. Matching positive degree coefficients with mathlib composition -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


open FormalMultilinearSeries

abbrev Series := FormalMultilinearSeries ℂ ℂ ℂ
abbrev expansion (a : ℕ → ℂ) : Series := ofScalars ℂ a

theorem along (p q : Series) (l : Composition n) :
    p.compAlongComposition q l (fun _ => 1) =
      p.coeff l.blocks.length * complexVertexProduct q.coeff l.blocks := by
  rw [compAlongComposition_apply,apply_eq_prod_smul_coeff,smul_eq_mul,mul_comm,
    l.blocks_length,← product]
  rfl

theorem composition (p q : Series) (hn : 0 < n) :
    (p.comp q).coeff n = p.coeff 1 * q.coeff n + nonlinear p.coeff q.coeff n := by
  change (∑ l : Composition n, p.compAlongComposition q l) (fun _ => 1) = _
  rw [sum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.single n hn))]
  simp only [along]
  rw [Composition.single_blocks]
  refine congrArg₂ (· + ·) (by simp [complexVertexProduct]) ?_
  exact blocks_bij hn (fun xs => p.coeff xs.length * complexVertexProduct q.coeff xs)

theorem expansion_coeff (a : ℕ → ℂ) : (expansion a).coeff = a :=
  funext fun _ => coeff_ofScalars

theorem coefficient_ext {p q : Series} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  funext n
  ext
  rw [apply_eq_prod_smul_coeff,apply_eq_prod_smul_coeff,h]

end Schroeder

end
end ANNS.ChapterIII.Dynamics
