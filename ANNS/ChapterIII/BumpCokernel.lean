module

public import ANNS.ChapterIII.BumpLinearDelta

/-! # ANNS III.2.181. Finite codimension of the difference of restrictions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set
open ANNS.ChapterIII.SectionTopology
attribute [local instance] has_ext
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {U V W T : Opens X} {n : ℕ} {ι κ : Type}
open Oka.Grauert.AnalyticSpace Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying
open ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
open scoped ANNS.ChapterIII.SectionTopology
open Oka.Transfer
open CategoryTheory.Abelian

/-- The difference of restrictions on actual sections, with their given
    complex scalar structures. -/
def diff (M : SheafOfModules.{0} X.R) (U V : Opens X) :
    Sec M U × Sec M V →ₗ[ℂ] Sec M (U ⊓ V) :=
  (SectionTopology.res M (inf_le_left : U ⊓ V ≤ U)).coprod
    (-(SectionTopology.res M (inf_le_right : U ⊓ V ≤ V)))

theorem diff_apply (a : Sec M U) (b : Sec M V) :
    diff (X := X) M U V (a,b) =
      rst M (inf_le_left : U ⊓ V ≤ U) a - rst M (inf_le_right : U ⊓ V ≤ V) b := by
  change rst M _ a + -rst M _ b = _
  rw [sub_eq_add_neg]

theorem diff_range :
    let _ := atOpenScalars (X := X) M (U ⊔ V) 1
    LinearMap.range (diff (X := X) M U V) =
      LinearMap.ker (obstructionLinear (X := X) M U V) := by
  let _ := atOpenScalars (X := X) M (U ⊔ V) 1
  let F := underlying (X := X) M
  let q := toDerived (X := X) M (U ⊔ V) 1
  ext x
  rw [LinearMap.mem_ker]
  change (∃ z, diff (X := X) M U V z = x) ↔ q (obstruction F U V x) = 0
  rw [map_eq_zero_iff q q.injective,obstruction_eq_zero]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨a,b,(diff_apply a b).symm⟩
  rintro ⟨a,b,e⟩
  exact ⟨(a,b),(diff_apply (X := X) (M := M) (U := U) (V := V) a b).trans e⟩

theorem diff_finite
    (k : let _ := atOpenScalars (X := X) M (U ⊔ V) 1
         FiniteDimensional ℂ (atOpen (X := X) M (U ⊔ V) 1)) :
    FiniteDimensional ℂ (Sec M (U ⊓ V) ⧸ LinearMap.range (diff (X := X) M U V)) := by
  let _ := atOpenScalars (X := X) M (U ⊔ V) 1
  let _ : FiniteDimensional ℂ (atOpen (X := X) M (U ⊔ V) 1) := k
  rw [diff_range]
  exact Module.Finite.equiv (obstructionLinear (X := X) M U V).quotKerEquivRange.symm

end ANNS.ChapterIII.Bumping
