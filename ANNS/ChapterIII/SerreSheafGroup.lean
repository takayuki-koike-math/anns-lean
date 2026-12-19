module

public import ANNS.ChapterIII.CartanSerreHausdorff
public import ANNS.ChapterIII.DolbeaultScalarComparison

/-! # ANNS III.2.121. The topological vector space of II.3.61 with the specified complex scalars -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

abbrev Coefficients (A : Atlas X) := Modules.Mod A.object.space.toRingedSpace

/-- A type synonym keeps the scalar structure and topology tied to the atlas. -/
def Group (A : Atlas X) (M : Coefficients A) (q : ℕ) :=
  (Underlying.D _ q).obj M

namespace Group

variable {M N : Coefficients A} (q : ℕ)

instance : AddCommGroup (Group A M q) := inferInstanceAs (AddCommGroup ((Underlying.D _ q).obj M))
instance : Module ℂ (Group A M q) := CartanSerre.scalarModule M A.object.scalar q
instance : TopologicalSpace (Group A M q) := CartanSerre.topology (R := A.object) M q
instance : IsModuleTopology ℂ (Group A M q) := ⟨rfl⟩
instance : ContinuousAdd (Group A M q) := IsModuleTopology.toContinuousAdd ℂ _
instance : ContinuousNeg (Group A M q) := ⟨by
  exact ((continuous_id (X := Group A M q)).const_smul (-1 : ℂ)).congr fun x ↦ neg_one_smul ℂ x⟩
instance : IsTopologicalAddGroup (Group A M q) := {}
instance [FiniteDimensional ℂ (Group A M q)] : T2Space (Group A M q) :=
  CartanSerre.module_hausdorff _

def raw (A : Atlas X) (M : Coefficients A) (q : ℕ) :
    let _ : Module ℂ ((Underlying.D _ q).obj M) := CartanSerre.scalarModule M A.object.scalar q
    let _ : TopologicalSpace ((Underlying.D _ q).obj M) := CartanSerre.topology (R := A.object) M q
    Group A M q ≃L[ℂ] (Underlying.D _ q).obj M :=
  ContinuousLinearEquiv.refl ℂ (Group A M q)

def change (f : M ≅ N) : Group A M q ≃ₗ[ℂ] Group A N q := by
  let e := ((Underlying.D _ q).mapIso f).toLinearEquiv
  exact
    { toFun := fun x ↦ e x
      map_add' := fun x y ↦ map_add e x y
      map_smul' := fun c x ↦ map_smul e (A.object.scalar c) x
      invFun := fun y ↦ e.symm y
      left_inv := fun x ↦ e.symm_apply_apply x
      right_inv := fun y ↦ e.apply_symm_apply y }

end Group

end Serre

end ANNS.ChapterIII.ComplexGeometry
