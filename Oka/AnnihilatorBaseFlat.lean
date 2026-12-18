module

public import Oka.AnnihilatorBaseKernel

/-! The annihilator of a finite module commutes with flat scalar extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnnihilatorBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type} [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module S N]
open scoped TensorProduct

variable {I : Type} [Fintype I]

theorem kernel_of_generators {s : I → M} (h : Submodule.span R (Set.range s) = ⊤) :
    LinearMap.ker (LinearMap.toSpanSingleton R (I → M) s) = Module.annihilator R M := by
  ext a
  constructor
  · intro t
    have d : a • s = 0 := t
    apply Module.mem_annihilator.mpr
    intro x
    have k : x ∈ Submodule.span R (Set.range s) := h.symm ▸ Submodule.mem_top
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp k
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => (smul_comm a (c i) (s i)).trans
      ((congrArg (c i • ·) (show a • s i = 0 from congrFun d i)).trans (smul_zero _))
  intro t
  change a • s = 0
  exact funext fun i => Module.mem_annihilator.mp t (s i)

theorem upper (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R S] :
    Module.annihilator S (S ⊗[R] M) ≤
      Ideal.map (algebraMap R S) (Module.annihilator R M) := by
  obtain ⟨n,s,h⟩ := Module.Finite.exists_fin (R := R) (M := M)
  intro z hz
  rw [← kernel_of_generators h]
  apply kernel
  rw [LinearMap.toSpanSingleton_apply,one_smul]
  apply (TensorProduct.piRight R S S (fun _ : Fin n => M)).injective
  rw [map_zero]
  funext i
  change z ⊗ₜ[R] s i = 0
  have e := Module.mem_annihilator.mp hz ((1 : S) ⊗ₜ[R] s i)
  rwa [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at e

theorem flat (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R S] :
    Module.annihilator S (S ⊗[R] M) =
      Ideal.map (algebraMap R S) (Module.annihilator R M) :=
  le_antisymm (upper R S M) (lower R S M)

theorem of_equiv (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R S]
    {N : Type} [AddCommGroup N] [Module S N] (e : S ⊗[R] M ≃ₗ[S] N) :
    Module.annihilator S N =
      Ideal.map (algebraMap R S) (Module.annihilator R M) := by
  rw [← flat]
  ext a
  rw [Module.mem_annihilator,Module.mem_annihilator]
  refine ⟨fun h u => e.injective (by rw [map_smul,h,map_zero]),?_⟩
  intro h u
  obtain ⟨v,rfl⟩ := e.surjective u
  rw [← map_smul,h,map_zero]
end Oka.Grauert.AnnihilatorBase
