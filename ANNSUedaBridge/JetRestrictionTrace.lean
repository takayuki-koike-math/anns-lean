module

public import ANNSUedaBridge.JetRestrictionSeparated

/-! # ANNS IV.2.27, IV.2.30. A representative Čech class and its image on the center -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
open Oka.Grauert Oka.Transfer

variable {h : IsComplexSpace R}

def toSupport (b : Panels h J U) (F : AbSheaf R.space.toTopCat) (q : ℕ) :
    Hc F U q →+ Hs (Trace.inv (X:=R.space.toTopCat) J.support F) q :=
  (kappa _ q ((Trace.tr_cover_iff (X:=R.space.toTopCat) J.support U).mpr b.covers)).comp
    (Trace.onCoh (X:=R.space.toTopCat) J.support F U q).hom.toAddMonoidHom

theorem toSupport_natural (b : Panels h J U) {F G : AbSheaf R.space.toTopCat}
    (f : F ⟶ G) (q : ℕ) (a : Hc F U q) :
    toSupport b G q (hm U f q a) =
      Sheaf.H.map ((invImage J).map f) q (toSupport b F q a) := by
  unfold toSupport
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  change kappa _ q ((Trace.tr_cover_iff (X:=R.space.toTopCat) J.support U).mpr b.covers)
    (Trace.onCoh (X:=R.space.toTopCat) J.support G U q (hm U f q a)) = _
  rw [FrechetCech.onCoh_natural,kappa_natural]
  rfl

/-- A map from a Čech quotient for a representative neighborhood to the
cohomology of the inverse image on the center. -/
def leg (b : Panels h J U) (m : Coherent M) (q : ℕ) :
    let _ := CoherentCech.scalars h m U q
    CoherentCech.Classes h m U q →ₗ[ℂ] onCenter J M q := by
  let _ := CoherentCech.models h m
  let _ := CoherentCech.scalars h m U q
  refine { (toSupport b ((additive R).obj M) q).comp
    (CoherentCech.ordered h m U q).toAddMonoidHom with map_smul' := ?_ }
  intro z x
  have e : CoherentCech.ordered h m U q (z • x) =
      hm U (mult M (R.scalar z)) q (CoherentCech.ordered h m U q x) :=
    Cech.smul_ordered (X:=OkaSpace.analytic h) M U q z x
  change toSupport b ((additive R).obj M) q (CoherentCech.ordered h m U q (z • x)) =
    Sheaf.H.map ((invImage J).map (mult M (R.scalar z))) q
      (toSupport b ((additive R).obj M) q (CoherentCech.ordered h m U q x))
  rw [e]
  exact toSupport_natural b _ q _

end JetCohomology
end ANNS.ChapterIV.SteinLimit
