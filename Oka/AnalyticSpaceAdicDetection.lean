module

public import Oka.AnalyticSpaceAdicSurjection

/-! A cofinal tower of infinitesimal tests for monomorphisms, epimorphisms and isomorphisms with target a higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {X Y : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (y : Y)
variable {P : SheafOfModules.{0} Y.R} {q : ℕ} (v : P ⟶ (image f q).obj M)

variable (a : P.IsFiniteType)

include a in
theorem mono_of_jets {Q : SheafOfModules.{0} Y.R} (u : P ⟶ Q)
    (b : ∀ p : Y, ∀ n, ∃ r ≥ n, Mono ((pull (thickPoint p r).inclusion).map u)) :
    Mono u := by
  apply (monic Y.scalars u).mpr
  intro p
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply FormalLifts.separated Y.T Y.atlas Y.scalars p (maximal Y.T p) a
    (StalkModule.maximal_ne_top p Y.T Y.atlas)
  intro n
  obtain ⟨r,e,t⟩ := b p n
  let _ := structureAt Y.scalars P p
  have l : truncate p r P x = 0 := by
    apply ComplexStalk.injective (thickPoint p r).space.scalars
      ((pull (thickPoint p r).inclusion).map u) (centre p r)
    rw [map_zero]
    exact (unitLinear_natural u (thickPoint p r).inclusion (centre p r) x).symm.trans
      ((congrArg (truncate p r Q) hx).trans (map_zero _))
  exact Submodule.smul_mono (Ideal.pow_le_pow_right (e.trans (Nat.le_succ r))) le_rfl
    ((truncate_kernel p r P x).mp l)

include a in
theorem mono_of_thick
    (b : ∀ p : Y, ∀ n, ∃ r ≥ n, Mono (changeOf v ((thickPoint p r).isPullback f))) :
    Mono v := by
  apply mono_of_jets a
  intro p n
  obtain ⟨r,e,t⟩ := b p n
  unfold changeOf at t
  exact ⟨r,e,mono_of_mono _ (change ((thickPoint p r).isPullback f) q M)⟩

include h m a in
theorem iso_of_thick
    (b : ∀ p : Y, ∀ n, ∃ r ≥ n, IsIso (changeOf v ((thickPoint p r).isPullback f))) :
    IsIso v := by
  have : Mono v := mono_of_thick v a fun p n => by
    obtain ⟨r,e,t⟩ := b p n
    exact ⟨r,e,inferInstance⟩
  have : Epi v := epi_of_thick h m v fun p n => by
    obtain ⟨r,e,t⟩ := b p n
    exact ⟨r,e,inferInstance⟩
  exact isIso_of_mono_of_epi v
end BaseChange
end Oka.Grauert.AnalyticSpace
