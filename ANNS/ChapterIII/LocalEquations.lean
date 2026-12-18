module

public import ANNS.ChapterIII.GeneratedIdeal
public import ANNS.ChapterIII.RestrictionCoherent

/-! # ANNS III.2.27. Finite families of sections on an actual open subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}
open Oka.Transfer (rst ρ rst_smul rst_sum rst_rst rst_zero)
open Oka.Grauert.Uniformity
open Set

variable {r : ℕ}

def generator (s : Fin r → Sec M ⊤) (i : Fin r) :
    Sec (hull s).toSheafOfModules ⊤ :=
  ⟨s i,by
    intro x hx
    refine ⟨⊤,𝟙 _,?_,hx⟩
    change rst M le_rfl (s i) ∈ Submodule.span (Coeff R ⊤)
      (Set.range (fun j ↦ rst M le_top (s j)))
    exact Submodule.subset_span ⟨i,rfl⟩⟩

theorem span_generators (s : Fin r → Sec M ⊤) :
    Spans (hull s).toSheafOfModules (generator s) := by
  apply (spans_iff_local _).mpr
  intro V _ t x hx
  obtain ⟨W,i,hw,hx'⟩ := t.property x hx
  change rst M i.le t.val ∈ Submodule.span (Coeff R W)
    (Set.range (fun j ↦ rst M le_top (s j))) at hw
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
  refine ⟨W,i.le,le_top,hx',a,?_⟩
  apply Subtype.ext
  change (hull s).ι.val.app (op W) _ = _
  rw [map_sum]
  exact ha

theorem coherent_family (hm : Coherent M) (s : Fin r → Sec M ⊤) :
    Coherent (hull s).toSheafOfModules :=
  hm.sub (hull s).ι (fun _ ↦ ⟨⊤,trivial,r,generator s,span_generators s⟩)

end ANNS.ChapterIII.Coherence
