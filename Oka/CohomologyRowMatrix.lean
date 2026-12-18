module

public import Oka.CohomologyRowLinear

/-! Rank of the block map (x,y) ↦ (g x, v x + f y) in arbitrary split coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open scoped ENat
variable {A B C D E F G H : Type}
variable [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup G] [Module ℂ G] [AddCommGroup H] [Module ℂ H]

variable (a : A →ₗ[ℂ] B) (b : A →ₗ[ℂ] C) (p : D →ₗ[ℂ] E) (s : D →ₗ[ℂ] F)
variable (M : A →ₗ[ℂ] D) (g : B →ₗ[ℂ] E) (v : B →ₗ[ℂ] F) (f : C →ₗ[ℂ] F)
variable (i : G →ₗ[ℂ] B) (t : F →ₗ[ℂ] H)
variable (l : ∀ x y, ∃ z, a z = x ∧ b z = y)
variable (r : ∀ z, p z = 0 → s z = 0 → z = 0)
variable (m : ∀ z, p (M z) = g (a z)) (n : ∀ z, s (M z) = v (a z) + f (b z))

include l m in
theorem first_projection :
    (LinearMap.range M).map p = LinearMap.range g := by
  ext y
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨a z,(m z).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨z,e,_⟩ := l x 0
    exact ⟨M z,⟨z,rfl⟩,by rw [m,e]⟩

include l m n in
theorem second_projection (h : LinearMap.ker g = LinearMap.range i) :
    (LinearMap.range M ⊓ LinearMap.ker p).map s =
      LinearMap.range (v.comp i) ⊔ LinearMap.range f := by
  ext y
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨⟨z,rfl⟩,w⟩,rfl⟩
    have e : a z ∈ LinearMap.range i := by
      rw [← h,LinearMap.mem_ker,← m]
      exact w
    obtain ⟨x,e⟩ := e
    exact ⟨v (a z),⟨x,by rw [LinearMap.comp_apply,e]⟩,f (b z),⟨_,rfl⟩,(n z).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨w,rfl⟩,rfl⟩
    obtain ⟨z,e,d⟩ := l (i x) w
    refine ⟨M z,⟨⟨z,rfl⟩,?_⟩,by rw [n,e,d,LinearMap.comp_apply]⟩
    change p (M z) = 0
    rw [m,e,← LinearMap.mem_ker,h]
    exact ⟨x,rfl⟩

include l r m n in
theorem rank [FiniteDimensional ℂ D] [FiniteDimensional ℂ F]
    (h : LinearMap.ker g = LinearMap.range i) (k : LinearMap.ker t = LinearMap.range f) :
    Module.finrank ℂ (LinearMap.range M) =
      Module.finrank ℂ (LinearMap.range g) +
        (Module.finrank ℂ (LinearMap.range (t.comp (v.comp i))) +
          Module.finrank ℂ (LinearMap.range f)) := by
  rw [dim_pair (LinearMap.range M) p s r,first_projection a b p M g l m,
    second_projection a b p s M g v f i l m n h,dim_quotient f _ t k]
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
