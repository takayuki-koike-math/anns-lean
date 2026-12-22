module

public import ANNS.ChapterIII.BumpComparison
public import ANNS.ChapterIII.BumpCech

/-! # ANNS III.2.160. The open Leray comparison is complex linear -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1530000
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
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Transfer

variable {B : ι → Opens X} [Cech.Models (X := X) M]

theorem action (h : OnUnion (underlying (X := X) M) B)
    (q : ℕ) (z : ℂ) (a : Cech.Classes (X := X) M B q) :
    result (X := TopCat.of X) B (Set.Subset.refl _) (Cech.ordered (X := X) M B q (z • a)) =
      Sheaf.H.map (Trace.map (iSup B : Opens X) (mult M (X.scalars z))) q
        (result (X := TopCat.of X) B (Set.Subset.refl _) (Cech.ordered (X := X) M B q a)) := by
  change kappa _ q h.1 (Trace.onCoh (iSup B : Opens X) (underlying (X := X) M) B q
    (Cech.ordered (X := X) M B q (z • a))) = _
  rw [Cech.smul_ordered,onCoh_natural,kappa_natural]
  rfl


def additiveTrace (h : OnUnion (underlying (X := X) M) B) (q : ℕ) :
    Cech.Classes (X := X) M B q ≃+ Hs (Trace.inv (iSup B : Opens X) (underlying (X := X) M)) q :=
  let F := underlying (X := X) M
  (Cech.ordered (X := X) M B q).trans ((AddEquiv.ofBijective
    (Trace.onCoh (iSup B : Opens X) F B q).hom.toAddMonoidHom
    (union_bijective F B q)).trans (AddEquiv.ofBijective _ (leray_bijective h q)))

abbrev traced (M : SheafOfModules.{0} X.R) (D : Opens X) (q : ℕ) :=
  ((SheafOfModules.toSheaf (Open.ring D X.R)).obj (Open.restrict D M)).H q

abbrev tracedScalars (M : SheafOfModules.{0} X.R) (D : Opens X) (q : ℕ) :
    Module ℂ (traced (X := X) M D q) :=
  complexModule (X := ↥D) (R := Open.ring D X.R)
    (OpenPart.space (X := X) D).scalars (Open.restrict D M) q

def linearTrace (h : OnUnion (underlying (X := X) M) B) (q : ℕ) :
    let _ := tracedScalars (X := X) M (iSup B) q
    Cech.Classes (X := X) M B q ≃ₗ[ℂ] traced (X := X) M (iSup B) q := by
  let D := iSup B
  let c := (OpenPart.space (X := X) D).scalars
  let F := underlying (X := X) M
  let _ := tracedScalars (X := X) M D q
  refine { (additiveTrace h q).trans (traceIso D F q) with map_smul' := ?_ }
  intro z a
  change traceIso D F q (result (X := TopCat.of X) B (Set.Subset.refl _)
      (Cech.ordered (X := X) M B q (z • a))) =
    Sheaf.H.map (mult (Open.restrict D M) (c z)) q
      (traceIso D F q (result (X := TopCat.of X) B (Set.Subset.refl _)
        (Cech.ordered (X := X) M B q a)))
  rw [action h,traceIso_natural,open_mult]
  rfl

def compareLinear (h : OnUnion (underlying (X := X) M) B) (q : ℕ) :
    let _ := atOpenScalars (X := X) M (iSup B) q
    Cech.Classes (X := X) M B q ≃ₗ[ℂ] atOpen (X := X) M (iSup B) q :=
  let _ := atOpenScalars (X := X) M (iSup B) q
  let c := (OpenPart.space (X := X) (iSup B)).scalars
  let _ := tracedScalars (X := X) M (iSup B) q
  (linearTrace h q).trans (linearComparison (Open.restrict (iSup B) M) c q).symm

end ANNS.ChapterIII.Bumping
