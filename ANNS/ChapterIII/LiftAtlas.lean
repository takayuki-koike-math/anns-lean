module

public import ANNS.ChapterIII.SpaceBundleAtlas

/-! # ANNS III.2.58. The atlas definition implies the cocycle identity before evaluation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

variable {ι : Type} {V : X.space → Type}
    [TopologicalSpace (TotalSpace (H r) V)]
    (C : Charts X r ι V)

def domain (i : ι) : Opens X.space :=
  ⟨(C.trivialization i).baseSet,(C.trivialization i).open_baseSet⟩

variable (g : ∀ i j, Mat X r (domain C i ⊓ domain C j))
    (e : ∀ i j x, x ∈ domain C i → x ∈ domain C j →
        C.transition i j x = realize X (g i j) x)

include e in
theorem unique (h : IsComplexSpace X) (hr : Reduced X)
    (g' : ∀ i j, Mat X r (domain C i ⊓ domain C j))
    (e' : ∀ i j x, x ∈ domain C i → x ∈ domain C j →
        C.transition i j x = realize X (g' i j) x) : g = g' := by
  funext i j
  apply eval_ext h hr
  intro x
  exact ((realize_at _ x.val x.property).symm.trans
    (e i j x.val x.property.1 x.property.2).symm).trans
      ((e' i j x.val x.property.1 x.property.2).trans (realize_at _ x.val x.property))

def lift (agrees : ∀ i j x, x ∈ domain C i → x ∈ domain C j →
    C.transition i j x = realize X (g i j) x) (h : IsComplexSpace X) (hr : Reduced X) : Data X r where
  I := ι
  U := domain C
  cover := top_unique fun x _ ↦ Opens.mem_iSup.mpr (C.cover x)
  matrix := g
  cocycle i j k := by
    apply eval_ext h hr
    intro x
    rcases x with ⟨x,⟨hi,hj⟩,hk⟩
    rw [map_mul,eval_res,eval_res,eval_res]
    have a := C.cocycle_identity i j k hi hj hk
    rw [agrees _ _ _ hi hj,agrees _ _ _ hj hk,agrees _ _ _ hi hk,
      realize_at (X := X) (g i j) x ⟨hi,hj⟩,realize_at (X := X) (g j k) x ⟨hj,hk⟩,
      realize_at (X := X) (g i k) x ⟨hi,hk⟩] at a
    exact a

def ofAtlas [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] (h : IsComplexSpace X) (hr : Reduced X)
    (linear : ∀ i, (C.trivialization i).IsLinear ℂ)
    (realizes : ∀ i j x, x ∈ domain C i → x ∈ domain C j →
        C.transition i j x = realize X (g i j) x) : Object X r where
  V := V
  A := lift C g realizes h hr
  charts := C
  linear := linear
  base _ := rfl
  change := realizes

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
