module

public import ANNS.ChapterIII.BumpLeray

/-! # ANNS III.2.160. Comparing the ambient Ext groups with the derived sections of the restricted module -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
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

/-- Cohomology on an open set in the sense of II.3.61 for the
    restricted structure sheaf and the restricted coefficient sheaf. -/
abbrev atOpen (M : SheafOfModules.{0} X.R) (U : Opens X) (q : ℕ) :=
  (sheafCohomology (TopCat.of ↥U) (Open.ring U X.R) ⊤ q).obj (Open.restrict U M)

abbrev atOpenScalars (M : SheafOfModules.{0} X.R) (U : Opens X) (q : ℕ) :
    Module ℂ (atOpen (X := X) M U q) :=
  scalarModule (Open.restrict U M) (OpenPart.space (X := X) U).scalars q

theorem open_mult (M : SheafOfModules.{0} X.R) (U : Opens X) (z : ℂ) :
    (Open.ab U).map (mult M (X.scalars z)) =
      mult (Open.restrict U M) ((OpenPart.space (X := X) U).scalars z) := by
  ext V x
  let j := Open.up_mono U (le_top (a := V.unop))
  change ρ X.R (le_top (a := Open.up U V.unop)) (X.scalars z) •
    (show Sec M (Open.up U V.unop) from x) =
    ρ X.R j (ρ X.R (le_top (a := Open.up U ⊤)) (X.scalars z)) •
      (show Sec M (Open.up U V.unop) from x)
  rw [Oka.Transfer.rr]

section Additive
variable {Y : Type} [TopologicalSpace Y] (V : Opens Y)
    (F : AbSheaf (TopCat.of Y)) (q : ℕ)

theorem trace_natural {G : AbSheaf (TopCat.of Y)} (f : F ⟶ G) :
    Trace.map (V : Set Y) f ≫ (TraceOpen.restrictIso V G).hom =
      (TraceOpen.restrictIso V F).hom ≫ (Open.ab V).map f :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat
    (Trace.incl (X := TopCat.of Y) (V : Set Y))).leftAdjointUniq (TraceOpen.adj V)).hom.naturality f

def traceIso :
    (Trace.inv (V : Set Y) F).H q ≃+ ((Open.ab V).obj F).H q :=
  let e := TraceOpen.restrictIso V F
  { Sheaf.H.map e.hom q with
    invFun := Sheaf.H.map e.inv q
    left_inv := fun x => by
      exact (Sheaf.H.map_comp_apply e.hom e.inv x).symm.trans
        (by rw [e.hom_inv_id]; exact Sheaf.H.map_id_apply _)
    right_inv := fun x => by
      exact (Sheaf.H.map_comp_apply e.inv e.hom x).symm.trans
        (by rw [e.inv_hom_id]; exact Sheaf.H.map_id_apply _) }

theorem traceIso_natural {G : AbSheaf (TopCat.of Y)} (f : F ⟶ G)
    (x : (Trace.inv (V : Set Y) F).H q) :
    traceIso V G q (Sheaf.H.map (Trace.map (V : Set Y) f) q x) =
      Sheaf.H.map ((Open.ab V).map f) q (traceIso V F q x) := by
  exact (Sheaf.H.map_comp_apply _ _ x).symm.trans
    ((congrArg (fun u => Sheaf.H.map u q x) (trace_natural V F f)).trans
      (Sheaf.H.map_comp_apply _ _ x))

theorem theta_iso [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] :
    Function.Bijective (theta (X := TopCat.of Y) (V := V) (Z := (V : Set Y)) (Set.Subset.refl _) F q) := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let _ : ParacompactSpace (TopCat.of (V : Set Y)) := inferInstanceAs (ParacompactSpace ↥V)
  exact theta_bijective (X := TopCat.of Y) V F q

end Additive

/-- The additive comparison is defined *before* choosing any covering. -/
def toDerived (M : SheafOfModules.{0} X.R) (U : Opens X) (q : ℕ) :
    ambient (underlying (X := X) M) U q ≃+ atOpen (X := X) M U q :=
  let F := underlying (X := X) M
  (AddEquiv.ofBijective _ (theta_iso U F q)).trans
    ((traceIso U F q).trans (Underlying.compare (X := TopCat.of ↥U) (R := Open.ring U X.R) (Open.restrict U M) q).symm)

theorem toDerived_apply (x : ambient (underlying (X := X) M) U n) :
    Underlying.compare (X := TopCat.of ↥U) (R := Open.ring U X.R) (Open.restrict U M) n (toDerived (X := X) M U n x) =
      traceIso U (underlying (X := X) M) n
        (theta (X := TopCat.of X) (V := U) (Z := (U : Set X)) (Set.Subset.refl _)
          (underlying (X := X) M) n x) :=
  (Underlying.compare (X := TopCat.of ↥U) (R := Open.ring U X.R) (Open.restrict U M) n).apply_symm_apply _

end ANNS.ChapterIII.Bumping


