module

public import ANNSUedaBridge.RadiusSeries

/-! # ANNS III.3.11. Closedness of the infinite system of polynomial coefficient equations. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


abbrev Pair := ℝ × (ℕ → ℂ)

theorem vertex_cont (xs : List ℕ) :
    Continuous (fun q : Pair => complexVertexProduct q.2 xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons i xs ih => exact ((continuous_apply i).comp continuous_snd).mul ih

theorem nonlinear_cont (n : ℕ) :
    Continuous (fun q : Pair => nonlinear (poly q.1).coeff q.2 n) := by
  apply continuous_finsetSum
  intro xs _
  exact ((poly_cont xs.length).comp continuous_fst).mul (vertex_cont xs)

def graph : Set Pair := {q | Recursion (poly q.1).coeff (rot q.1) q.2}

theorem graph_closed : IsClosed graph := by
  have t : graph = {q : Pair | q.2 0 = 0} ∩ {q : Pair | q.2 1 = 1} ∩
      ⋂ n : ℕ, ⋂ (_ : 2 ≤ n),
        {q : Pair | (rot q.1 ^ n - rot q.1) * q.2 n =
          nonlinear (poly q.1).coeff q.2 n} := by
    ext q
    simp only [graph,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun a => ⟨⟨a.zero,a.one⟩,a.step⟩,fun a => ⟨a.1.1,a.1.2,a.2⟩⟩
  rw [t]
  have d (n : ℕ) : Continuous (fun q : Pair => q.2 n) :=
    (continuous_apply n).comp continuous_snd
  refine ((isClosed_eq (d 0) continuous_const).inter
    (isClosed_eq (d 1) continuous_const)).inter ?_
  refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
  have c := rotation_cont.comp (continuous_fst (Y:=ℕ → ℂ))
  exact isClosed_eq (((c.pow n).sub c).mul (d n)) (nonlinear_cont n)

end Stability
end
end ANNS.ChapterIII.Dynamics
