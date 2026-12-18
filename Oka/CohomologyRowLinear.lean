module

public import Oka.FibreCohomologyExactLinear

/-! Decomposing a finite-dimensional subspace by two projections and by a quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open scoped ENat
variable {A B C D E F G H : Type}
variable [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup G] [Module ℂ G] [AddCommGroup H] [Module ℂ H]

theorem dim_map (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (p : E →ₗ[ℂ] F) :
    Module.finrank ℂ S = Module.finrank ℂ (S.map p) +
      Module.finrank ℂ (S ⊓ LinearMap.ker p : Submodule ℂ E) := by
  have e : LinearMap.ker (p.domRestrict S) = (S ⊓ LinearMap.ker p).submoduleOf S := by
    ext x
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  rw [← LinearMap.finrank_range_add_finrank_ker (p.domRestrict S),
    LinearMap.range_domRestrict,e,(Submodule.submoduleOfEquivOfLe inf_le_left).finrank_eq]

theorem dim_pair (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (p : E →ₗ[ℂ] F) (q : E →ₗ[ℂ] G)
    (h : ∀ x, p x = 0 → q x = 0 → x = 0) :
    Module.finrank ℂ S = Module.finrank ℂ (S.map p) +
      Module.finrank ℂ ((S ⊓ LinearMap.ker p).map q) := by
  have i : Function.Injective (q.domRestrict (S ⊓ LinearMap.ker p)) := by
    intro x y e
    exact sub_eq_zero.mp (Subtype.ext (h _ (x - y).property.2 (by
      change q (x.val - y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr e)))
  rw [dim_map S p,← LinearMap.range_domRestrict _ q,LinearMap.finrank_range_of_inj i]

theorem dim_quotient (f : A →ₗ[ℂ] E) (g : B →ₗ[ℂ] E) (p : E →ₗ[ℂ] F)
    [FiniteDimensional ℂ E] (h : LinearMap.ker p = LinearMap.range f) :
    Module.finrank ℂ (LinearMap.range g ⊔ LinearMap.range f : Submodule ℂ E) =
      Module.finrank ℂ (LinearMap.range (p.comp g)) + Module.finrank ℂ (LinearMap.range f) := by
  have z : Submodule.map p (LinearMap.range f) = ⊥ := by
    rw [← h]
    exact Submodule.map_le_iff_le_comap.mpr (show LinearMap.ker p ≤ Submodule.comap p ⊥ from
      fun _ b => b) |>.antisymm bot_le
  rw [dim_map _ p,h,inf_eq_right.mpr le_sup_right,Submodule.map_sup,z,sup_bot_eq,LinearMap.range_comp]
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
