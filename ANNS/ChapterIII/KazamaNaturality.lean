module

public import ANNS.ChapterIII.KazamaBandRestriction

/-! # ANNS III.2.199. Naturality in both degrees, and the dichotomy on the two-chart complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
variable (A : Windows a) (c : Circular U) (hu : ‖u‖ = 1)

variable (d : Circular V) (h : V ≤ U)

theorem zero_natural (x : H0 A (c hu)) :
    zeroIso A d hu (restrictZero A (c hu) (d hu) h x) =
      restrictFixed (c hu) (d hu) h (zeroIso A c hu x) :=
  Subtype.ext (mean_cutBand h A.mpos A.second x.val.2)

theorem one_natural (x : One A (c hu)) :
    oneIso A d hu (restrictOne A (c hu) (d hu) h x) =
      res (c hu) (d hu) h (oneIso A c hu x) := by
  refine Submodule.Quotient.induction_on _ x fun g => ?_
  exact congrArg (proj (d hu)) (difference_cut A h g)

theorem class_natural (g : E1 A U) :
    restrictOne A (c hu) (d hu) h (classOne A (c hu) g) =
      classOne A (d hu) (cutE1 A h g) := rfl

theorem one_self (x : One A (c hu)) :
    restrictOne A (c hu) (c hu) le_rfl x = x := by
  apply (oneIso A c hu).injective
  rw [one_natural A c hu c,res_self]

theorem one_comp {W : Opens ℂ} (e : Circular W) (k : W ≤ V) (x : One A (c hu)) :
    restrictOne A (d hu) (e hu) k (restrictOne A (c hu) (d hu) h x) =
      restrictOne A (c hu) (e hu) (k.trans h) x := by
  apply (oneIso A e hu).injective
  rw [one_natural A d hu e,one_natural A c hu d,one_natural A c hu e,res_comp]

theorem finite_one (k : Nonresonant u) :
    FiniteDimensional ℂ (One A (circular_star hu)) ↔ Bound u := by
  let e := oneIso A circular_star hu
  refine ⟨fun _ => (finite_iff (circular_star hu) hu k).mp ?_,fun i => ?_⟩
  · exact Module.Finite.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
  exact Module.Finite.of_injective (starOne A hu i).toLinearEquiv.toLinearMap
    (starOne A hu i).injective

theorem hausdorff_one (k : Nonresonant u) :
    T2Space (One A (circular_star hu)) ↔ Bound u := by
  let e := oneIso A circular_star hu
  refine ⟨fun _ => (hausdorff_iff (circular_star hu) hu k).mp ?_,fun i => ?_⟩
  · exact e.symm.toHomeomorph.isEmbedding.t2Space
  exact (starOne A hu i).toHomeomorph.isEmbedding.t2Space

theorem one_dichotomy {θ : ℝ} (i : Irrational θ) :
    let p := circular_star (phase_norm θ)
    (Bound (phase θ) → Nonempty (One A p ≃L[ℂ] ℂ) ∧ Module.finrank ℂ (One A p) = 1) ∧
    (¬ Bound (phase θ) → ¬ T2Space (One A p) ∧ ¬ FiniteDimensional ℂ (One A p)) := by
  have k := regular i
  refine ⟨fun e => ⟨⟨starOne A (phase_norm θ) e⟩,?_⟩,fun e =>
    ⟨fun t => e ((hausdorff_one A (phase_norm θ) k).mp t),fun t => e ((finite_one A (phase_norm θ) k).mp t)⟩⟩
  exact (starOne A (phase_norm θ) e).toLinearEquiv.finrank_eq.trans (Module.finrank_self _)

end ANNS.ChapterIII.Kazama.Suspension

