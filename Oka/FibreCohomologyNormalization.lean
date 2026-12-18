module

public import Oka.FibreCohomologySpecialize
public import Oka.ResidueRankTests

/-! The two choices of the target identification differ by an explicit automorphism. Kernel and numerical tests agree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 75000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
theorem relabel {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {P Q : SheafOfModules.{0} pt.R} (p : pt) (u : P ⟶ Q)
    (s : E ≃ₗ[ℂ] G pt.scalars P p) (e d : G pt.scalars Q p ≃ₗ[ℂ] F) (v : E) :
    (e.symm.trans d) (transport p u s e v) = transport p u s d v :=
  congrArg d (e.symm_apply_apply (morph pt.scalars p u (s v)))

variable {X Y : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)

def renormalize : ↥(group f M q y) ≃ₗ[ℂ] ↥(group f M q y) :=
  (point (pullback.snd f (pointIn y)) (Cohomology.restriction f M y) q star).symm.trans
    (toGerm f M q y).symm

theorem beta_transport :
    beta f M q y = transport star (pointMap f M q y) (residueEquiv (pointIn y) star _)
      (point (pullback.snd f (pointIn y)) (Cohomology.restriction f M y) q star) := rfl

theorem normalize_beta (v : residue f M q y) :
    renormalize f M q y (beta f M q y v) = specialize f M q y v := by
  rw [beta_transport]
  unfold renormalize specialize
  exact relabel star (pointMap f M q y) (residueEquiv (pointIn y) star _)
    (point (pullback.snd f (pointIn y)) (Cohomology.restriction f M y) q star)
    (toGerm f M q y).symm v

theorem same_kernel :
    LinearMap.ker (specialize f M q y) = LinearMap.ker (beta f M q y) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← normalize_beta]
  exact (map_eq_zero_iff (renormalize f M q y) (renormalize f M q y).injective)

theorem same_cokernel :
    Module.finrank ℂ (↥(group f M q y) ⧸ LinearMap.range (specialize f M q y)) =
      defects f M y q :=
  transport_corank star (pointMap f M q y) (residueEquiv (pointIn y) star _)
    (toGerm f M q y).symm

theorem same_rank (h : ProperSupport f.base M) (m : Coherent X.R M) :
    Module.finrank ℂ (LinearMap.range (specialize f M q y)) = ranks f M y q := by
  let _ := fibre_finite f M q y h m
  suffices t : defects f M y q + Module.finrank ℂ (LinearMap.range (specialize f M q y)) =
      defects f M y q + ranks f M y q from Nat.add_left_cancel t
  rw [balance h m,← same_cokernel]
  exact Submodule.finrank_quotient_add_finrank _

theorem specialize_bijective :
    Function.Bijective (specialize f M q y) ↔ IsIso (pointMap f M q y) :=
  transport_bijective star (pointMap f M q y) (residueEquiv (pointIn y) star _)
    (toGerm f M q y).symm
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
