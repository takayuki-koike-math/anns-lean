module

public import Oka.CohomologyCompute

/-! The complex-linear connecting morphism from global sections to first cohomology. Its kernel consists exactly of the liftable sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open Stein Transfer AnalyticSheaf Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : ShortComplex (SheafOfModules.{0} R)}


abbrev sectionsModule (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) :
    Module ℂ (Sec M ⊤) := Module.compHom _ c

def zeroEquiv (c : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) :
    let _ := sectionsModule c M
    let _ := complexModule c M 0
    Sec M ⊤ ≃ₗ[ℂ] (under M).H 0 :=
  let _ := sectionsModule c M
  let _ := complexModule c M 0
  { hzero M with map_smul' := fun a x => hzero_smul (c a) x }

def boundary (c : ℂ →+* Coeff R ⊤) (h : S.ShortExact) :
    let _ := sectionsModule c S.X₃
    let _ := complexModule c S.X₁ 1
    Sec S.X₃ ⊤ →ₗ[ℂ] (under S.X₁).H 1 := by
  let _ := sectionsModule c S.X₃
  let _ := complexModule c S.X₁ 1
  let d := Sheaf.H.δ (under_exact h) 0 1 rfl
  refine { d.comp (hzero S.X₃).toAddMonoidHom with map_smul' := ?_ }
  intro a x
  change d (hzero _ (c a • x)) = _
  rw [hzero_smul]
  exact delta_smul _ h 0 _

theorem boundary_zero (c : ℂ →+* Coeff R ⊤) (h : S.ShortExact) (x : Sec S.X₃ ⊤) :
    boundary c h x = 0 ↔ ∃ y, action S.g ⊤ y = x := by
  constructor
  · exact fun hx => Sheaf.H.longSequence_equiv₀_exact₃ (under_exact h)
      (isTerminalTop (α := Opens X)) x hx
  · rintro ⟨y,rfl⟩
    let T := S.map (SheafOfModules.toSheaf R)
    have he : hzero _ (action S.g ⊤ y) =
        Sheaf.H.map T.g 0 (hzero S.X₂ y) :=
      (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X)) T.g y).symm
    change Sheaf.H.δ (under_exact h) 0 1 rfl (hzero _ (action S.g ⊤ y)) = 0
    rw [he]
    exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
      ((Sheaf.H.longSequence_exact (under_exact h) 0 1 rfl).zero 1)) (hzero S.X₂ y)

theorem boundary_surjective (c : ℂ →+* Coeff R ⊤) (h : S.ShortExact)
    (h₁ : Subsingleton ((under S.X₂).H 1)) :
    Function.Surjective (boundary c h) := by
  intro x
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (under_exact h) x (h₁.elim _ _) rfl
  obtain ⟨s,hs⟩ := (hzero S.X₃).surjective y
  exact ⟨s,(congrArg (Sheaf.H.δ (under_exact h) 0 1 rfl) hs).trans hy⟩

end Oka.Grauert.Serre
