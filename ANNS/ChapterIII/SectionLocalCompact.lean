module

public import ANNS.ChapterIII.SectionSingle
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # III.2.166. Local compact restriction on ambient quotient presentations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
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

variable {P : Ambient} (f : OpenPart.space V ⟶ P.obj) {D L B : Opens P}

theorem compact (m : Coherent P.A.R (ambientModule f M))
    (g : I → Sec (ambientModule f M) B) (hg : Spans (ambientModule f M) g)
    (i : D ≤ B) (j : L ≤ D) (H : SteinOpen P.A D) (G : SteinOpen P.A L)
    (u : Place P.A D) (c : IsCompact (closure (L : Set P))) (l : closure (L : Set P) ⊆ D) :
    let _ := (presentation f m g hg i H).H.t
    let _ := (presentation f m g hg (j.trans i) G).H.t
    IsCompactOperator (rst M (window_mono f j)) := by
  let A := presentation f m g hg i H
  let T := presentation f m g hg (j.trans i) G
  exact ((u.compact j c l).pi I).descend
    (B := A.H.space) (B' := T.H.space)
    (q := A.project.toAddMonoidHom) (q' := T.project.toAddMonoidHom)
    (u := rst M (window_mono f j)) A.cont T.cont A.onto (project_res f m g hg i j H G)

end Window

/-- Around each point there is a smaller patch on which the restriction is compact. -/
theorem compact_near (m : Coherent X.R M) (x : X) (hx : x ∈ U) :
    ∃ (W L : Opens X) (_ : W ≤ U) (k : L ≤ W) (A : Presentation M W)
      (T : Presentation M L), x ∈ L ∧
        (let _ := A.H.t; let _ := T.H.t; IsCompactOperator (rst M k)) := by
  obtain ⟨V,hv,P,f,h,_⟩ := local_model x
  let t : V := ⟨x,hv⟩
  obtain ⟨D,hd,l⟩ := window_near f h.isEmbedding (x := t) hx
  have b := ambient_coherent f m h.isProperMap
  obtain ⟨B,hb,⟨F⟩⟩ := frames_near P.atlas.coherent b (f.base t)
  obtain ⟨W,i,hw,H,d⟩ := bounded_stein P.atlas (f.base t) (U := D ⊓ B) ⟨hd,hb⟩
  obtain ⟨n,hn⟩ := d W le_rfl
  obtain ⟨u⟩ := place H hn
  obtain ⟨K,hK,hy,hk⟩ := exists_compact_subset W.isOpen hw
  obtain ⟨L,j,hl,G⟩ := P.atlas (f.base t) ⟨interior K,isOpen_interior⟩ hy
  have le : closure (L : Set P) ⊆ K :=
    closure_minimal (fun _ hx ↦ interior_subset (j hx)) hK.isClosed
  have k : L ≤ W := fun _ a ↦ hk (interior_subset (j a))
  let o := F.z (i.trans inf_le_right)
  exact ⟨window f W,window f L,(window_mono f (i.trans inf_le_left)).trans l,window_mono f k,
    Window.presentation f b F.g F.gen o H,Window.presentation f b F.g F.gen (k.trans o) G,
    (mem_window f t).mpr hl,Window.compact f b F.g F.gen o k H G u
      (hK.of_isClosed_subset isClosed_closure le) (le.trans hk)⟩

end ANNS.ChapterIII.SectionTopology
