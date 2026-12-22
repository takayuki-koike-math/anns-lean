module

public import ANNS.ChapterIII.BumpRestriction

/-! # ANNS III.2.160. Leray comparison on unions of Stein opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1810000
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

/-- Changing from the Oka open restriction to the inverse image used in
    the open Leray comparison of II.3.118 preserves acyclicity. -/
theorem trace_vanish (m : Oka.AnalyticSheaf.Coherent X.R M) (i : U ≤ V)
    (s : SteinOpen X.A U) (q : ℕ) (t : 0 < q) :
    Subsingleton (Sheaf.H'.{0} (Trace.inv (V : Set X) (underlying (X := X) M)) q
      (Trace.tr (X := TopCat.of X) (V : Set X) U)) := by
  let Y := AnalyticSpace.OpenPart.space (X := X) V
  let e := TraceOpen.restrictIso V (underlying (X := X) M)
  let j := ((Sheaf.cohomologyPresheafFunctor.{0} _ q).mapIso e).app
    (op (Trace.tr (X := TopCat.of X) (V : Set X) U))
  have h : Subsingleton (Sheaf.H'.{0} ((Open.ab V).obj (underlying (X := X) M)) q
      (Open.down V U)) :=
    acyclic (X := Y) (M := Open.restrict V M) (Open.coherent V m) (Presentation.down_stein i s) q t
  constructor
  intro x y
  exact (ConcreteCategory.bijective_of_isIso j.hom).1 (a₁ := x) (a₂ := y) (h.elim _ _)

theorem on_union (m : Oka.AnalyticSheaf.Coherent X.R M) {B : ι → Opens X}
    (s : ∀ i, SteinOpen X.A (B i)) : OnUnion (underlying (X := X) M) B := by
  refine ⟨(Trace.tr_cover_iff _ _).mpr (Set.Subset.refl _),?_⟩
  intro n t _ q p
  have i : meet (X := TopCat.of X) B t ≤ iSup B := fun _ h => le_iSup B (t 0) (h 0)
  exact trace_vanish m i (Cech.stein_intersections s t) q p

section Transition
variable {Y : TopCat.{0}} {F : AbSheaf Y} {B : ι → Opens Y} {C : κ → Opens Y}
    [T2Space (TopCat.of ((iSup B : Opens Y) : Set Y))]
    [ParacompactSpace (TopCat.of ((iSup B : Opens Y) : Set Y))]
    [T2Space (TopCat.of ((iSup C : Opens Y) : Set Y))]
    [ParacompactSpace (TopCat.of ((iSup C : Opens Y) : Set Y))]

/-- Natural comparison on the unions. The assumed surjection may have a
    larger source open than the union of the big family. -/
theorem onto_refinement {D : Opens Y} (r : Refinement B C)
    (b : OnUnion F B) (c : OnUnion F C) (j : iSup B ≤ D) {q : ℕ}
    (h : Function.Surjective (restrictCoh F ((union_le r).trans j) q)) :
    Function.Surjective (onH F.obj r q) := by
  intro x
  obtain ⟨y,hy⟩ := h (ambientEquiv c q x)
  obtain ⟨z,hz⟩ := (ambientEquiv b q).surjective (restrictCoh F j q y)
  refine ⟨z,(ambientEquiv c q).injective ?_⟩
  rw [ambientEquiv_refine b c r z,hz]
  exact (restrictCoh_comp (union_le r) j y).symm.trans hy

end Transition

end ANNS.ChapterIII.Bumping

