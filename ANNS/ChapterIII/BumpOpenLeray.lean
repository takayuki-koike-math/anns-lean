module

public import ANNS.ChapterIII.BumpLeray
public import ANNS.ChapterIII.BumpSteinCover

/-! # ANNS III.2.160. A finite Leray cover on the restricted ringed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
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

theorem leray (m : Oka.AnalyticSheaf.Coherent X.R M) {B : ι → Opens X}
    (s : ∀ i, SteinOpen X.A (B i)) (e : iSup B = ⊤) :
    Leray (underlying (X := X) M) B := by
  refine ⟨e,?_⟩
  intro n t _ q p
  exact acyclic m (Cech.stein_intersections s t) q p

namespace SteinCover
variable (P : SteinCover X.A U W)

abbrev trace : P.I → Opens ↥U := fun i => Open.down U (P.small i)

theorem trace_covers : iSup P.trace = ⊤ := by
  apply top_unique
  intro x _
  have h : x.val ∈ iSup P.small := P.covers.symm ▸ x.property
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

theorem trace_stein (i : P.I) : SteinOpen (onOpen X.A U) (P.trace i) :=
  Presentation.down_stein ((le_iSup P.small i).trans_eq P.covers) (P.inner i)

theorem trace_leray (m : Oka.AnalyticSheaf.Coherent X.R M) :
    Leray (underlying (X := OpenPart.space (X := X) U) (Open.restrict U M)) P.trace :=
  leray (X := OpenPart.space (X := X) U) (M := Open.restrict U M) (Open.coherent U m)
    P.trace_stein P.trace_covers

end SteinCover

end ANNS.ChapterIII.Bumping
