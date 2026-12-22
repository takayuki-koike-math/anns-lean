module

public import ANNS.ChapterIII.SectionCompactOpen
public import Oka.AnalyticSpaceCoordinatesChart
public import Oka.AnalyticSpaceGrauert
public import Oka.GrauertDegreeZero

/-! # III.2.166. Local embeddings and coherent coefficients in reduced ambient spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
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

/-- Passing to this ambient space does not reduce the space being embedded. -/
def reducedModel (Y : AnalyticSpace) : Ambient where
  carrier := Y
  A := Y.A
  atlas := Y.atlas
  charts := (scalar_context Y.atlas).some

theorem local_model (x : X) :
    ∃ (V : Opens X), x ∈ V ∧ ∃ (P : Ambient) (f : OpenPart.space V ⟶ P.obj),
      Topology.IsClosedEmbedding f.base ∧ Montel.Smooth P.A := by
  obtain ⟨V,hv,I,fi,W,j,c⟩ := Coordinates.locally_embeddable x
  let Z := OpenPart.space W
  let P := reducedModel Z
  have e (z : ℂ) : P.obj.scalars z = Z.scalars z :=
    (reduce_constant Z z).symm
  let f : OpenPart.space V ⟶ P.obj :=
    ofValues j.base j.lift.σ j.values (fun z ↦ (congrArg (pull j.lift.σ ⊤) (e z)).trans
      (j.constants z))
  exact ⟨V,hv,P,f,c.closed,affine_open_smooth W⟩

variable {P : Ambient} (f : OpenPart.space V ⟶ P.obj)

abbrev ambientModule (M : SheafOfModules.{0} X.R) : SheafOfModules.{0} P.A.R :=
  push f.lift.σ (Open.restrict V M)

theorem ambient_coherent (m : Coherent X.R M) (p : IsProperMap f.base) :
    Coherent P.A.R (ambientModule f M) :=
  coherent_via_iso (zeroth f.lift.σ _).symm
    (AnalyticSpace.grauert f p (Open.coherent V m) 0)

abbrev window (D : Opens P) : Opens X :=
  Open.up V (pre f.base D)

theorem mem_window {D : Opens P} (x : V) : x.val ∈ window f D ↔ f.base x ∈ D :=
  Open.up_mem V x

theorem window_mono {D L : Opens P} (k : L ≤ D) : window f L ≤ window f D :=
  Open.up_mono V (pre_le f.base k)

theorem window_near (h : Topology.IsEmbedding f.base) {x : V} (hx : x.val ∈ U) :
    ∃ W : Opens P, f.base x ∈ W ∧ window f W ≤ U := by
  obtain ⟨O,hO,he⟩ := h.isInducing.isOpen_iff.mp (Open.down V U).isOpen
  refine ⟨⟨O,hO⟩,?_,?_⟩
  · change x ∈ f.base ⁻¹' O
    rw [he]
    exact hx
  · rintro y ⟨z,hz,rfl⟩
    change z ∈ f.base ⁻¹' O at hz
    rw [he] at hz
    exact hz

end ANNS.ChapterIII.SectionTopology
