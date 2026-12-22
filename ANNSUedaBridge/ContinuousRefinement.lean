module

public import ANNSUedaBridge.CompactRestriction

/-! # ANNS IV.2.27. Restriction of cocycles is continuous and preserves the derived class. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
open ANNS.ChapterII.OrderedCech
namespace Panels
variable {D E : Panels C}

/-- Refinement in the ambient surface. -/
structure Refines (D E : Panels C) where
  index : Fin D.size → Fin E.size
  le : ∀ i,D.patch i ≤ E.patch (index i)

namespace Refines
variable (r : Refines D E)

def pair (r : Refines D E) (i j : Fin D.size) : E.cycles →L[ℂ] space (D.patch i ⊓ D.patch j) := by
  let q : E.cycles →L[ℂ] space (E.patch (r.index i) ⊓ E.patch (r.index j)) :=
    { toFun v := v.val (r.index i) (r.index j)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := (continuous_apply _).comp ((continuous_apply _).comp continuous_subtypeVal) }
  exact (restrictMap (inf_le_inf (r.le i) (r.le j))).comp q

def pull (r : Refines D E) : E.cycles →L[ℂ] D.cycles := by
  let q : E.cycles →L[ℂ] D.Edges := ContinuousLinearMap.pi
    (fun i => ContinuousLinearMap.pi (fun j => r.pair i j))
  refine q.codRestrict D.cycles ?_
  intro v i j k x hi hj hk
  exact v.property _ _ _ x (r.le i hi) (r.le j hj) (r.le k hk)

theorem pull_class (v : E.cycles) : D.toGerm (r.pull v) = E.toGerm v := by
  let p : Refinement (X := TopCat.of C) E.trace D.trace :=
    ⟨r.index,fun i _ hi => r.le i hi⟩
  apply (E.analytic v).class_refine (D.analytic (r.pull v)) p
  intro i j x hi hj
  exact restricted_stalk (inf_le_inf (r.le i) (r.le j))
    (v.val (r.index i) (r.index j)) (x := x.val) ⟨hi,hj⟩

end Refines

end Panels

end
end ANNS.ChapterIV.JetTopology
