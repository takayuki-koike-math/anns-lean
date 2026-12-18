module

public import Oka.HilbertSamuelQuotients

/-! Right exactness after truncation and the rank formula for images and quotients. -/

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

variable {f : V →ₗ[R] W} {g : W →ₗ[R] U}

theorem mapBlock_complex (I : Ideal R) (z : ∀ x, g (f x) = 0) (n : ℕ) :
    (mapBlock I f n).range ≤ (mapBlock I g n).ker := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,rfl⟩ := (adic I V _).mkQ_surjective w
  rw [LinearMap.mem_ker,mapBlock_mk,mapBlock_mk,z,map_zero]

theorem mapBlock_exact (I : Ideal R) (a : Function.Exact f g)
    (s : Function.Surjective g) (n : ℕ) :
    Function.Exact (mapBlock I f n) (mapBlock I g n) := by
  apply LinearMap.exact_iff.mpr
  refine le_antisymm ?_ (mapBlock_complex I (fun x => (a _).mpr ⟨x,rfl⟩) n)
  intro w hw
  obtain ⟨y,rfl⟩ := (adic I W _).mkQ_surjective w
  rw [LinearMap.mem_ker,mapBlock_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hw
  have e : g y ∈ (I ^ (n+1) • (⊤ : Submodule R W)).map g := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr s]
    exact hw
  obtain ⟨b,t,h⟩ := e
  obtain ⟨x,k⟩ := (a (y-b)).mp (by rw [map_sub,h,sub_self])
  refine ⟨(adic I V _).mkQ x,?_⟩
  rw [mapBlock_mk,k,map_sub,show (adic I W (n+1)).mkQ b = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr t,sub_zero]

theorem kernel_numbers (h : FiniteBlocks I W) (s : Function.Surjective g) (n : ℕ) :
    numbers I U n + Module.finrank ℂ (mapBlock I g n).ker = numbers I W n := by
  let _ := h n
  have k := (mapBlock I g n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (mapBlock_surjective I s n),finrank_top] at k
  exact k

theorem exact_numbers (h : FiniteBlocks I W) (a : Function.Exact f g)
    (s : Function.Surjective g) (n : ℕ) :
    numbers I U n + Module.finrank ℂ (mapBlock I f n).range = numbers I W n := by
  rw [← LinearMap.exact_iff.mp (mapBlock_exact I a s n)]
  exact kernel_numbers h s n

theorem upper_numbers (h : FiniteBlocks I W) (l : FiniteBlocks I V) (a : Function.Exact f g)
    (s : Function.Surjective g) (n : ℕ) :
    numbers I W n ≤ numbers I U n + numbers I V n := by
  let _ := l n
  rw [← exact_numbers h a s n]
  exact Nat.add_le_add_left (LinearMap.finrank_range_le _) _
end Oka.Grauert.HilbertSamuel
