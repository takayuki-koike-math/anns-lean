module

public import Oka.CohomologyLinearMaps
public import Oka.LinearBoundary

/-! The first cohomology of the kernel of an epimorphism, measured by the rank of restriction on sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (c : ℂ →+* Coeff R ⊤)
variable {C : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)


def global (a : M ⟶ N) :
    let _ := sectionsModule c M
    let _ := sectionsModule c N
    Sec M ⊤ →ₗ[ℂ] Sec N ⊤ :=
  let _ := sectionsModule c M
  let _ := sectionsModule c N
  { toFun := action a ⊤
    map_add' := map_add _
    map_smul' := fun z s => map_smul (action a ⊤) (c z) s }

theorem exact_boundary :
    let _ := sectionsModule c C.X₂
    let _ := sectionsModule c C.X₃
    let _ := complexModule c C.X₁ 1
    Function.Exact (global c C.g) (boundary c h) :=
  fun x => boundary_zero c h x

theorem exact_one :
    let _ := sectionsModule c C.X₃
    let _ := complexModule c C.X₁ 1
    let _ := complexModule c C.X₂ 1
    Function.Exact (boundary c h) (linearMap c 1 C.f) := by
  dsimp only
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (under_exact h) x hx rfl
    obtain ⟨s,hs⟩ := (hzero C.X₃).surjective y
    exact ⟨s,(congrArg (Sheaf.H.δ (under_exact h) 0 1 rfl) hs).trans hy⟩
  · rintro ⟨s,rfl⟩
    exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
      ((Sheaf.H.longSequence_exact (under_exact h) 0 1 rfl).zero 2)) (hzero C.X₃ s)

include h in
theorem surj_one (hz : Subsingleton ((under C.X₃).H 1)) :
    Function.Surjective (linearMap c 1 C.f) := by
  intro x
  exact Sheaf.H.longSequence_exact₂ (under_exact h) x (hz.elim _ _)

include h in
theorem first_rank (hz : Subsingleton ((under C.X₃).H 1)) :
    let _ := sectionsModule c C.X₂
    let _ := sectionsModule c C.X₃
    let _ := complexModule c C.X₁ 1
    let _ := complexModule c C.X₂ 1
    FiniteDimensional ℂ (Sec C.X₃ ⊤) → FiniteDimensional ℂ ((under C.X₁).H 1) →
    Module.finrank ℂ ((under C.X₁).H 1) + Module.finrank ℂ (global c C.g).range =
      Module.finrank ℂ ((under C.X₂).H 1) + Module.finrank ℂ (Sec C.X₃ ⊤) := by
  let _ := sectionsModule c C.X₂
  let _ := sectionsModule c C.X₃
  let _ := complexModule c C.X₁ 1
  let _ := complexModule c C.X₂ 1
  dsimp only
  intro _ _
  have e := (boundary c h).finrank_range_add_finrank_ker
  have f := (linearMap c 1 C.f).finrank_range_add_finrank_ker
  rw [(exact_boundary c h).linearMap_ker_eq] at e
  rw [(exact_one c h).linearMap_ker_eq,LinearMap.range_eq_top.mpr (surj_one c h hz),finrank_top] at f
  rw [← f,← e,add_assoc]
end Oka.Grauert.Serre
