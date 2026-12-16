module

public import ANNS.ChapterII.CompactTupleRefinement
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Skyscraper

/-! # II.3.110–116. Traces of open covers and the inverse-image sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable (Z : Set X)

def incl : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

abbrev inv (F : AbSheaf X) : AbSheaf (TopCat.of Z) :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} (incl Z)).obj F

abbrev tr (U : Opens X) : Opens (TopCat.of Z) := (Opens.map (incl Z)).obj U

theorem tr_mono {U V : Opens X} (h : U ≤ V) : tr Z U ≤ tr Z V := fun _ hx ↦ h hx

theorem tr_meet (U : ι → Opens X) (t : Fin (n+1) → ι) :
    tr Z (meet U t) = meet (tr Z ∘ U) t := rfl

theorem tr_cover_iff (U : ι → Opens X) :
    iSup (tr Z ∘ U) = ⊤ ↔ Z ⊆ (iSup U : Opens X) := by
  constructor
  · intro h x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h.ge (show (⟨x,hx⟩ : Z) ∈ (⊤ : Opens (TopCat.of Z)) from trivial))
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  · intro h
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h x.property)
    exact Opens.mem_iSup.mpr ⟨i,hi⟩

def refine {U : ι → Opens X} {V : κ → Opens X} (r : Refinement U V) :
    Refinement (tr Z ∘ U) (tr Z ∘ V) := ⟨r.index,fun i ↦ tr_mono Z (r.le i)⟩

end ANNS.ChapterII.OrderedCech.Comparison.Trace
