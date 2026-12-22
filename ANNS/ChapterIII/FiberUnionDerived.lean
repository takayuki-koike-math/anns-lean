module

public import ANNS.ChapterIII.FiberUnionComparison

/-! # ANNS III.2.206–209. Canonical maps to the first right-derived sections on open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2240000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)

abbrev sheaf := underlying (X := X) M
abbrev cochains (U : I → Opens X) (q : ℕ) := A (sheaf (X := X) M) U q
abbrev classes (U : I → Opens X) := Hc (sheaf (X := X) M) U 1

def into (e : iSup U = W) : classes (X := X) M U →+ atOpen (X := X) M W 1 :=
  (toDerived (X := X) M W 1).toAddMonoidHom.comp (atDomain (sheaf (X := X) M) e)

theorem into_inj (e : iSup U = W) : Injective (into (X := X) M e) :=
  (toDerived (X := X) M W 1).injective.comp (injective _ e)

theorem into_surj (e : iSup U = W) (h : OnUnion (sheaf (X := X) M) U) :
    Surjective (into (X := X) M e) :=
  (toDerived (X := X) M W 1).surjective.comp (surjective _ e h)

def derived (e : iSup U = W) (t : cochains (X := X) M U 1)
    (ht : d (sheaf (X := X) M) U 1 t = 0) : atOpen (X := X) M W 1 :=
  into (X := X) M e (cl t ht)

theorem derived_zero (e : iSup U = W) (t : cochains (X := X) M U 1)
    (ht : d (sheaf (X := X) M) U 1 t = 0) :
    derived (X := X) M e t ht = 0 ↔ ∃ v, d (sheaf (X := X) M) U 0 v = t := by
  unfold derived
  rw [← map_zero (into (X := X) M e),(into_inj (X := X) M e).eq_iff,cl_zero_iff]

theorem derived_eq (e : iSup U = W) (t s : cochains (X := X) M U 1)
    (ht : d (sheaf (X := X) M) U 1 t = 0) (hs : d (sheaf (X := X) M) U 1 s = 0) :
    derived (X := X) M e t ht = derived (X := X) M e s hs ↔
      ∃ v, d (sheaf (X := X) M) U 0 v = t - s := by
  unfold derived
  rw [(into_inj (X := X) M e).eq_iff,cl_change]

theorem derived_restrict (r : Refinement U V) (e : iSup U = W) (f : iSup V = Z)
    (i : Z ≤ W) (t : cochains (X := X) M U 1) (ht : d (sheaf (X := X) M) U 1 t = 0) :
    restrictDerived (X := X) M i 1 (derived (X := X) M e t ht) =
      derived (X := X) M f (pull (sheaf (X := X) M).obj r 1 t) (by rw [d_pull,ht,map_zero]) := by
  unfold derived into
  rw [← cl_pull r t ht]
  exact (restrict_toDerived (X := X) (M := M) i 1 _).trans
    (congrArg (toDerived (X := X) M Z 1) (restrict _ r e f i (cl t ht)))

end ANNS.ChapterIII.FiberExpansion.UnionOne
