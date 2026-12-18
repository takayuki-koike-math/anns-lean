module

public import Oka.TopDegreePresentation
public import Oka.ForsterSupportDimension
public import Oka.UniformTuples
public import Oka.SharpMultiplier

/-! Canonical coordinate projections and sections exhibit each finite tuple object as a finite sum of copies of the unit. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open Presentation SiteSections
variable {I : Type} {n : ℕ}

abbrev basis (Y : AnalyticSpace) (j : I) : Sec (tuples Y.R I) ⊤ :=
  Pi.single (M := fun _ : I => Coeff Y.R ⊤) j (1 : Coeff Y.R ⊤)

def coord (Y : AnalyticSpace) (j : I) : tuples Y.R I ⟶ SheafOfModules.unit Y.R where
  val := {
    app := fun U => ModuleCat.ofHom (X := ModuleCat.of (Coeff Y.R U.unop) (Row Y.R I U.unop))
      (Y := Sec (SheafOfModules.unit Y.R) U.unop)
      { toFun := fun s => s j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    naturality := by intro U V i; ext x; rfl }

theorem basis_coord (Y : AnalyticSpace) (j i : I) :
    Nullstellensatz.times (basis Y j) ≫ coord Y i = if i = j then 𝟙 _ else 0 := by
  split
  · next e =>
    subst i
    ext U
    change (1 : Coeff Y.R U.unop) * ρ Y.R (le_top (a := U.unop))
      (Pi.single (M := fun _ : I => Coeff Y.R ⊤) j (1 : Coeff Y.R ⊤) j) = 1
    simp
  · next e =>
    ext U
    change (1 : Coeff Y.R U.unop) * ρ Y.R (le_top (a := U.unop))
      (Pi.single (M := fun _ : I => Coeff Y.R ⊤) j (1 : Coeff Y.R ⊤) i) = 0
    simp [Pi.single_eq_of_ne e]

theorem summand (Y : AnalyticSpace) (n : ℕ) :
    Projection.FiniteSummand (Y := Y) (tuples Y.R (Fin n)) := by
  refine ⟨n,coord Y,fun j => Nullstellensatz.times (basis Y j),?_⟩
  have c (i : Fin n) :
      (∑ j : Fin n, coord Y j ≫ Nullstellensatz.times (basis Y j)) ≫ coord Y i = (𝟙 _) ≫ coord Y i := by
    rw [Preadditive.sum_comp]
    rw [Finset.sum_eq_single i]
    · rw [Category.assoc,basis_coord,ite_eq_left rfl,Category.comp_id,Category.id_comp]
    · intro j _ h
      rw [Category.assoc,basis_coord,ite_eq_right (Ne.symm h),comp_zero]
    · simp
  ext U a
  exact funext fun i => DFunLike.congr_fun (congrArg (fun f => action f U.unop) (c i)) a
end Oka.Grauert.AnalyticSpace.TopDegree
