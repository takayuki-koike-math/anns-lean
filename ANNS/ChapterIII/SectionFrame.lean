module

public import ANNS.ChapterIII.SectionContinuity
public import ANNS.ChapterIII.SectionEmbedding
public import Oka.CutModuleGraph

/-! # III.2.166. Finite presentations near every point, including nilpotent structures -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

namespace Window

variable {P : Ambient} (f : OpenPart.space V ⟶ P.obj)
variable {D L B : Opens P}

abbrev source (D : Opens P) : Source X (window f D) :=
  ⟨P,V,f,D,le_rfl⟩

theorem combine (g : I → Sec (ambientModule f M) B) (i : D ≤ B) (a : I → P.functions D) :
    (source f D).combine (M := M) (fun r ↦ rst (ambientModule f M) i (g r)) a =
      lin g i a := by
  unfold Source.combine lin
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact congrArg (· • (show Sec M (window f D) from rst (ambientModule f M) i (g r)))
    (ρ_id (R := X.R) (pull f.lift.σ D (a r)))

def presentation (m : Coherent P.A.R (ambientModule f M)) (g : I → Sec (ambientModule f M) B)
    (hg : Spans (ambientModule f M) g) (i : D ≤ B) (H : SteinOpen P.A D) :
    Presentation M (window f D) where
  source := source f D
  I := I
  s r := rst (ambientModule f M) i (g r)
  onto := by
    intro x
    obtain ⟨a,ha⟩ := span_solve H m hg i x
    exact ⟨a,(combine f g i a).trans ha⟩

theorem project_res (m : Coherent P.A.R (ambientModule f M))
    (g : I → Sec (ambientModule f M) B) (hg : Spans (ambientModule f M) g)
    (i : D ≤ B) (j : L ≤ D) (H : SteinOpen P.A D) (G : SteinOpen P.A L)
    (a : I → P.functions D) :
    rst M (window_mono f j) ((presentation f m g hg i H).project a) =
      (presentation f m g hg (j.trans i) G).project (cut j a) := by
  have e := congrArg (rst (ambientModule f M) j) (combine f g i a)
  exact e.trans ((lin_cut g i a j).trans (combine f g (j.trans i) (cut j a)).symm)

end Window

/-- An ambient quotient presentation can be taken inside any prescribed neighborhood. -/
theorem presentation_near (m : Coherent X.R M) (x : X) (hx : x ∈ U) :
    ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ∃ Q : Presentation M W, Montel.Smooth Q.source.P.A := by
  obtain ⟨V,hv,P,f,h,sm⟩ := local_model x
  let t : V := ⟨x,hv⟩
  obtain ⟨D,hd,l⟩ := window_near f h.isEmbedding (x := t) hx
  have b := ambient_coherent f m h.isProperMap
  obtain ⟨B,hb,⟨F⟩⟩ := frames_near P.atlas.coherent b (f.base t)
  obtain ⟨W,i,hw,H⟩ := P.atlas (f.base t) (D ⊓ B) ⟨hd,hb⟩
  exact ⟨window f W,(window_mono f (i.trans inf_le_left)).trans l,(mem_window f t).mpr hw,
    Window.presentation f b F.g F.gen (F.z (i.trans inf_le_right)) H,sm⟩

theorem cover_exists (m : Coherent X.R M) (U : Opens X) :
    ∃ C : Cover M U, ∀ i, Montel.Smooth (C.model i).source.P.A := by
  choose D i j d using fun x : U => presentation_near m x.val x.property
  obtain ⟨s,hs,e⟩ := isOpen_iUnion_countable (fun x : U ↦ (D x : Set X)) (fun x ↦ (D x).isOpen)
  let := hs.to_subtype
  refine ⟨⟨s,fun x ↦ D x.val,fun x ↦ i x.val,?_,fun x ↦ (d x.val).choose⟩,
    fun x ↦ (d x.val).choose_spec⟩
  intro x hx
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (e.ge (mem_iUnion.mpr ⟨⟨x,hx⟩,j ⟨x,hx⟩⟩))
  exact ⟨⟨y,hy⟩,hm⟩

end ANNS.ChapterIII.SectionTopology
