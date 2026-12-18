module

public import ANNS.ChapterIII.OpenSheets

/-! # ANNS III.2.42. Each local sheet is biholomorphic to the open set below it -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace ChartOver

variable {I : Type} [TopologicalSpace I] [DiscreteTopology I] {U V : Opens Y} (a : ChartOver F U I)

variable (v : V ≤ U) (i : I) (h : ∀ p, F p ∈ V → LocalIso A B F p)

include h in
theorem forward :
    (A.openAtlas (a.sheet v i)).Regular (B.openAtlas V) (a.sheetEquiv v i) := by
  intro p
  apply (to_open_iff V _).mpr
  have e : F p.val ∈ V := (a.onto v i p).property
  exact (h _ e).1.comp (F := Subtype.val) (x := p)
    ((A.open_embedding (a.sheet v i)).immersion.regular p)

include h in
theorem backward :
    (B.openAtlas V).Regular (A.openAtlas (a.sheet v i)) (a.sheetEquiv v i).symm := by
  intro p
  apply (to_open_iff (a.sheet v i) _).mpr
  have e : F (a.restrict v i p) ∈ V := by rw [a.restrict_right v i p]; exact p.property
  apply LocalIso.lift (u := a.restrict v i) (h _ e) (a.restrict_continuous v i).continuousAt
  have he : F ∘ a.restrict v i = (Subtype.val : V → Y) := funext (a.restrict_right v i)
  rw [he]
  exact (B.open_embedding V).immersion.regular p

def sheetIso (hh : ∀ p, F p ∈ V → LocalIso A B F p) : (A.openAtlas (a.sheet v i)).Biholo (B.openAtlas V) :=
  ⟨a.sheetEquiv v i,a.forward v i hh,a.backward v i hh⟩

end ChartOver

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
