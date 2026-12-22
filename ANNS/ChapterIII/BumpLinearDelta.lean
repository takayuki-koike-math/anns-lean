module

public import ANNS.ChapterIII.BumpSplitting

/-! # ANNS III.2.181. Complex linearity of the Mayer-Vietoris obstruction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2240000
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

theorem derived_mult (z : ℂ) (x : ambient (underlying (X := X) M) U n) :
    let _ := atOpenScalars (X := X) M U n
    toDerived (X := X) M U n (x.comp (Ext.mk₀ (mult M (X.scalars z))) (add_zero _)) =
      z • toDerived (X := X) M U n x := by
  let c := (OpenPart.space (X := X) U).scalars
  let _ := atOpenScalars (X := X) M U n
  let _ := tracedScalars (X := X) M U n
  apply (linearComparison (Open.restrict U M) c n).injective
  rw [map_smul]
  change Underlying.compare (X := TopCat.of ↥U) (R := Open.ring U X.R) (Open.restrict U M) n
      (toDerived (X := X) M U n _) =
    Sheaf.H.map (mult (Open.restrict U M) (c z)) n
      (Underlying.compare (X := TopCat.of ↥U) (R := Open.ring U X.R) (Open.restrict U M) n
        (toDerived (X := X) M U n x))
  rw [toDerived_apply,toDerived_apply,theta_map,traceIso_natural,open_mult]
  rfl

/-- The target carries the scalar action of the right derived functor
    on the restricted space. -/
def obstructionLinear (M : SheafOfModules.{0} X.R) (U V : Opens X) :
    let _ := atOpenScalars (X := X) M (U ⊔ V) 1
    Sec M (U ⊓ V) →ₗ[ℂ] atOpen (X := X) M (U ⊔ V) 1 := by
  let _ := atOpenScalars (X := X) M (U ⊔ V) 1
  let F := underlying (X := X) M
  let q := toDerived (X := X) M (U ⊔ V) 1
  refine { q.toAddMonoidHom.comp (obstruction F U V) with map_smul' := ?_ }
  intro z x
  change q (obstruction F U V ((mult M (X.scalars z)).hom.app _ x)) =
    z • q (obstruction F U V x)
  rw [obstruction_natural]
  exact derived_mult z _

end ANNS.ChapterIII.Bumping

