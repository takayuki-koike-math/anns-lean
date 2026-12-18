module

public import ANNS.ChapterIII.ReductionOnBase
public import ANNS.ChapterIII.ReductionFunctor
public import Oka.HolomorphicDirect

/-! # ANNS III.2.169. Pullback of reduced functions on the original spaces -/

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

open LocalCoordinates

namespace ThickModel

open Reduction Oka Oka.Stein

open Oka.Transfer (pre pull)

variable (h : IsComplexSpace R) (kT : IsComplexSpace T) (f : R ⟶ T)

theorem pull_reduced (V : Opens T.space) (s : Coeff (reducedSheaf T) V) :
    ∃ t : Coeff (reducedSheaf R) (pre f.val.base V),
      ∀ x : pre f.val.base V, (functions h).ev x t =
        (functions kT).ev ⟨f.val.base x,x.property⟩ s := by
  let u := Reduction.map f
  let W := (Opens.map u.val.base).obj ((nil T).pre V)
  have i : (nil R).pre (pre f.val.base V) ≤ W := by
    intro z hz
    change topology T (u.val.base z) ∈ V
    rw [map_base]
    exact hz
  let b : Sections (object R).space W := u.val.c.app (op ((nil T).pre V)) s
  refine ⟨(object R).space.presheaf.map (homOfLE i).op b,fun x ↦ ?_⟩
  let p := point (R := R) x
  let q : W := ⟨p.val,i p.property⟩
  have he : (⟨u.val.base q.val,q.property⟩ : (nil T).pre V) =
      point (R := T) ⟨f.val.base x,x.property⟩ := by
    apply Subtype.ext
    exact (topology T).injective (map_base f q.val)
  exact (AnalyticGeometry.value_res (R := object R) i b p).trans
    ((LocRingSpC.remark_3_95 u (V := (nil T).pre V) q s).trans
      (congrArg (fun y : (nil T).pre V ↦ (object T).value (U := (nil T).pre V) y s) he))

def reducedMap : Oka.Grauert.Map (functions h) (functions kT) f.val.base :=
  Oka.Grauert.Map.ofPull (pull_reduced h kT f)

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
