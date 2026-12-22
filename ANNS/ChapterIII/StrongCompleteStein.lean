module

public import ANNS.ChapterIII.EmbeddedRunge
public import ANNS.ChapterIII.GrauertBallCover

/-! # ANNS III.2.157 and 165. Strong 1-completeness on arbitrary complex spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1810000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R)

open ANNS.ChapterIII.Bumping.Support
open Contraction (sublevel)

open Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}

open Potentials Oka.Grauert
variable {ι : Type} {B : ι → Opens R.space}

/-- A continuous exhaustion with local C² strictly plurisubharmonic
    ambient extensions already gives Steinness of the original space. -/
theorem stein_of_strict (k : Continuous v) (e : Exhausts v)
    (p : CkStrictOn (base h) 2 v univ) : SteinSpace R := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact (stein_iff_oka h).mpr (Embedded.stein (ThickModel.atlas h) k e p)

/-- The converse following III.2.157, with the exact exhaustion
    hypothesis of III.2.151 and no smoothness hypothesis on the space. -/
theorem stein_of_complete (s : StronglyOneComplete h) : SteinSpace R := by
  obtain ⟨v,k,e,p⟩ := s
  exact stein_of_strict h
    (continuous_iff_continuousAt.mpr fun x => CkAt.cont (k x trivial)) e p

theorem stein_iff : SteinSpace R ↔ StronglyOneComplete h :=
  ⟨complete_of_stein h,stein_of_complete h⟩

/-- III.2.165 with the alternative hypothesis. The coefficients belong to
    the original structure sheaf, with its nilpotents, in both conclusions. -/
theorem cartan_of_complete (s : StronglyOneComplete h) (l : Coherent M) :
    Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  cartan h (stein_of_complete h s) l

theorem cartan_compact_of_complete (s : StronglyOneComplete h) (l : Coherent M) :
    Cartan.CompactGeneration M :=
  cartan_compact h (stein_of_complete h s) l

theorem leray_of_complete (l : Coherent M)
    (s : ∀ i, StronglyOneComplete (Contraction.open_complex h (B i))) (e : iSup B = ⊤) :
    Leray (CoherentCech.sheaf M) B :=
  Bump.stein_leray h l (fun i => stein_of_complete _ (s i)) e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
