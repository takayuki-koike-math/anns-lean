module

public import ANNS.ChapterIII.BundleFromCocycle
public import ANNS.ChapterIII.BundleSheafIso
public import ANNS.ChapterII.GeometricDescentComparison

/-! # ANNS III.2.12. Recovery of an arbitrary locally free module, with the coefficient formula -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

/-- A bundled presentation is used only to take isomorphism classes. -/
structure Object (A : Atlas X) (r : ℕ) where
  V : X → Type
  [add : ∀ x, AddCommGroup (V x)]
  [scalar : ∀ x, Module ℂ (V x)]
  [top : TopologicalSpace (TotalSpace (H r) V)]
  data : Presentation A V r

attribute [instance] Object.add Object.scalar Object.top

namespace Object

variable (P : Object A r)

abbrev sheaf : Modules.Mod (space A.functions) := P.data.sheaf

theorem rank : Modules.Rank P.sheaf r := P.data.locally_free

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold P.data.total.object := P.data.manifold

end Object

namespace Gluing

variable {M : Modules.Mod (space A.functions)} (b : Frames M r)

def ofFrames : Object A r where
  V := GeometricDescent.Fiber b.transition
  data := bundle b.transition

def recover : M ≅ (ofFrames b).sheaf :=
  GeometricDescent.comparison b (charts b.transition)

theorem recover_read (i : b.I) {T : Opens X} (h : T ≤ b.U i) (a : sec M T) (y : T) :
    (ofFrames b).data.read i y.val
      ((ofFrames b).data.predicate.ev ((recover b).hom.val.app (Opposite.op T) a) y) =
        atPoint A.functions y ∘ ((b.e i).coord h a) :=
  GeometricDescent.comparison_read b (charts b.transition) i h a y

def ofModule (h : Modules.Rank M r) : Object A r :=
  ofFrames (Frames.ofRank h)

def sectionIso (h : Modules.Rank M r) : M ≅ (ofModule h).sheaf :=
  recover (Frames.ofRank h)

end Gluing

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
