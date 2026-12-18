module

public import Oka.HilbertSamuelQuotients
public import Oka.FormalComparisonRees

/-! The image on truncated quotients controls every quotient detected by the original map, with a uniform Artin--Rees shift. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}

omit [Module ℂ R] [Module R V] [Module R U] [Module R W] in
theorem rank_bound {f : V →ₗ[ℂ] W} {g : V →ₗ[ℂ] U} [FiniteDimensional ℂ W]
    (l : f.ker ≤ g.ker) (s : Function.Surjective g) :
    Module.finrank ℂ U ≤ Module.finrank ℂ f.range := by
  let t := f.ker.liftQ g l
  have e : Function.Surjective t := by
    intro y
    obtain ⟨x,rfl⟩ := s y
    exact ⟨f.ker.mkQ x,rfl⟩
  let _ := Module.Finite.equiv f.quotKerEquivRange.symm
  rw [← f.quotKerEquivRange.finrank_eq]
  exact LinearMap.finrank_le_finrank_of_surjective e

def project (I : Ideal R) (f : V →ₗ[R] W) (n : ℕ) :=
  (adic I W (n+1)).mkQ.comp (f.restrictScalars ℂ)

theorem project_surjective (I : Ideal R) {g : V →ₗ[R] U}
    (s : Function.Surjective g) (n : ℕ) : Function.Surjective (project I g n) :=
  (adic I U _).mkQ_surjective.comp s

theorem project_range (I : Ideal R) (f : V →ₗ[R] W) (n : ℕ) :
    (project I f n).range ≤ (mapBlock I f n).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,mapBlock_mk I f n x⟩

theorem correction_rank [IsNoetherianRing R] [Module.Finite R W]
    (h : FiniteBlocks I W) (f : V →ₗ[R] W) {g : V →ₗ[R] U}
    (l : f.ker ≤ g.ker) (s : Function.Surjective g) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ,
      numbers I U n ≤ Module.finrank ℂ (mapBlock I f (j+n)).range := by
  obtain ⟨k,t⟩ := FormalComparison.correction I f
  refine ⟨k,fun j v n => ?_⟩
  let _ := h (j+n)
  refine le_trans (rank_bound ?_ (project_surjective I s n))
    (Submodule.finrank_mono (project_range I f _))
  intro x hx
  have e : f x ∈ I ^ (j+(n+1)) • (⊤ : Submodule R W) := by
    rw [← Nat.add_assoc]
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (show (adic I W (j+n+1)).mkQ (f x) = 0 from hx)
  obtain ⟨y,b,a⟩ := t j v (n+1) x e
  have u : g y = 0 := l b
  change (adic I U (n+1)).mkQ (g x) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have z : g (x-y) ∈ adic I U (n+1) := maps_adic I g _ a
  rwa [map_sub,u,sub_zero] at z
end Oka.Grauert.HilbertSamuel
