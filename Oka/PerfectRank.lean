module

public import Oka.PerfectRealization

/-! The dimension formula and finiteness at the residue field. The target need not be known finite dimensional in advance. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {a : (I → k) →ₗ[k] (J → k)} {b : (J → k) →ₗ[k] (K → k)}
variable {C : Cochains R} {j : ℕ} {T : Type} [AddCommGroup T] [Module k T]

variable (h : ε.comp c = RingHom.id k)
variable (s : Presents C j (RingHom.ker ε) A B)
variable (w : Evaluates ε A a) (u : Evaluates ε B b) (D : Classes C j c T)

include h s w u D in
theorem exact_fibre :
    ∃ v : b.ker →ₗ[k] T, Function.Surjective v ∧
      Submodule.map b.ker.subtype v.ker = LinearMap.range a := by
  obtain ⟨_,_,rfl,rfl,m,r⟩ := s
  exact ⟨realize h r u D,realize_onto h r u D,realize_kernel h r u D m w⟩

include h s u D in
theorem finite : FiniteDimensional k T := by
  obtain ⟨_,G,_,rfl,_,r⟩ := s
  have := G.finite
  exact Module.Finite.of_surjective _ (realize_onto h r u D)

include h s w u D in
theorem dimension [Fintype J] :
    Module.finrank k T + Module.finrank k a.range + Module.finrank k b.range =
      Fintype.card J := by
  obtain ⟨v,hv,e⟩ := exact_fibre h s w u D
  have t := v.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hv,finrank_top,← b.ker.finrank_map_subtype_eq v.ker,e] at t
  rw [t,add_comm,b.finrank_range_add_finrank_ker,Module.finrank_pi]

include h s w u D in
theorem formula [Fintype J] :
    Module.finrank k T = Fintype.card J -
      (Module.finrank k a.range + Module.finrank k b.range) := by
  rw [← dimension h s w u D,add_assoc,Nat.add_sub_cancel]
end Oka.Grauert.Perfect
