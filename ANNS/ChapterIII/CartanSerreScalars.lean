module

public import ANNS.ChapterII.UnderlyingComparison
public import Oka.CohomologyScalars

/-! # II.3.66 is linear over the global section ring -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre

open ANNS.ChapterII ANNS.ChapterII.Underlying
open Oka Oka.Transfer Oka.Grauert.Serre
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} (M : SheafOfModules.{0} R)

/-- The additive comparison intertwines scalar multiplication, including in positive degrees. -/
theorem compare_smul (s : Coeff R ⊤) (q : ℕ) (x : (D R q).obj M) :
    Underlying.compare M q (s • x) =
      Sheaf.H.map (mult M s) q (Underlying.compare M q x) := by
  induction q generalizing M with
  | zero =>
    let e := ((sheafCohomology_zero (TopCat.of X) R ⊤).app M).toLinearEquiv
    let t := isTerminalTop (α := Opens (TopCat.of X))
    change (Sheaf.H.equiv₀.{0} ((SheafOfModules.toSheaf R).obj M) t).symm (e (s • x)) =
      Sheaf.H.map (mult M s) 0 ((Sheaf.H.equiv₀.{0} ((SheafOfModules.toSheaf R).obj M) t).symm (e x))
    rw [map_smul, Sheaf.H.equiv₀_symm_naturality]
    apply congrArg (Sheaf.H.equiv₀.{0} ((SheafOfModules.toSheaf R).obj M) t).symm
    change s • e x = ρ R (le_top : (⊤ : Opens X) ≤ ⊤) s • e x
    rw [Transfer.ρ_id]
  | succ q ih =>
    obtain ⟨y,hy⟩ := onto (short M) q x
    subst x
    have u : s • δ (short M) q y = δ (short M) q (s • y) :=
      ((δ (short M) q).hom.map_smul s y).symm
    let a := short M
    exact (congrArg (Underlying.compare M (q+1)) u).trans <|
      (compare_δ a q (s • y)).trans <|
      (congrArg (δ' a q) (ih (Underlying.sequence M).X₃ y)).trans <|
      (delta_smul s a q (Underlying.compare _ q y)).trans <|
        congrArg (Sheaf.H.map (mult M s) (q+1)) (compare_δ a q y).symm

/-- Scalars on II.3.61 are restricted along the given map of constant sections. -/
abbrev scalarModule (c : ℂ →+* Coeff R ⊤) (q : ℕ) :
    Module ℂ ((D R q).obj M) := Module.compHom _ c

def linearComparison (c : ℂ →+* Coeff R ⊤) (q : ℕ) :
    let _ := scalarModule M c q
    let _ := complexModule c M q
    (D R q).obj M ≃ₗ[ℂ] ((SheafOfModules.toSheaf R).obj M).H q :=
  let _ := scalarModule M c q
  let _ := complexModule c M q
  { (Underlying.compare M q) with map_smul' := fun z x => compare_smul M (c z) q x }

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre


