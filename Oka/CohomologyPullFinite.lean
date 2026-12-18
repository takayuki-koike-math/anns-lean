module

public import Oka.FiniteComparisonCohomology

/-! Compatibility of the finite direct-image isomorphism with the connecting map for every short exact sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologyPull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan FiniteComparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {i : TopCat.of X ⟶ TopCat.of Y} {F G : AbSheaf X}
variable {C : ShortComplex (AbSheaf X)} (h : C.ShortExact)
variable [T2Space X] (k : FiniteOver i) (q : ℕ)

include h in
omit [T2Space X] in
theorem to_step : ∃ a : C ⟶ step C.X₁, a.τ₁ = 𝟙 C.X₁ := by
  have := h.mono_f
  have := h.epi_g
  let b := Injective.factorThru (Injective.ι C.X₁) C.f
  have u : C.f ≫ b = (step C.X₁).f := Injective.comp_factorThru _ _
  have v : C.f ≫ b ≫ (step C.X₁).g = 0 := by
    rw [← Category.assoc,u,ShortComplex.zero]
  refine ⟨ShortComplex.homMk (𝟙 C.X₁) b (h.exact.desc _ v) ?_ (h.exact.g_desc _ v).symm,rfl⟩
  rw [Category.id_comp,u]

theorem step_formula (F : AbSheaf X) (x : (step F).X₃.H q) :
    cohomology k F (q+1) (Sheaf.H.δ (step_exact F) q (q+1) rfl x) =
      Sheaf.H.δ (directAb_exact k (step_exact F)) q (q+1) rfl
        (cohomology k (step F).X₃ q x) :=
  (FiniteComparison.shift k (comparison k q) F).choose_spec x

theorem finite_delta (x : C.X₃.H q) :
    cohomology k C.X₁ (q+1) (Sheaf.H.δ h q (q+1) rfl x) =
      Sheaf.H.δ (directAb_exact k h) q (q+1) rfl (cohomology k C.X₃ q x) := by
  obtain ⟨a,ha⟩ := to_step h
  have b := Sheaf.H.δ_naturality _ _ rfl h (step_exact C.X₁) a x
  have r := Sheaf.H.δ_naturality _ _ rfl (directAb_exact k h)
    (directAb_exact k (step_exact C.X₁)) (pushArrow i a) (cohomology k C.X₃ q x)
  change Sheaf.H.δ (directAb_exact k (step_exact C.X₁)) q (q+1) rfl
    (Sheaf.H.map ((directAb i).map a.τ₃) q _) =
    Sheaf.H.map ((directAb i).map a.τ₁) (q+1) _ at r
  rw [ha,Sheaf.H.map_id_apply] at b
  rw [ha,CategoryTheory.Functor.map_id,Sheaf.H.map_id_apply] at r
  rw [← b,step_formula,FiniteComparison.natural,r]
end Oka.Grauert.CohomologyPull
