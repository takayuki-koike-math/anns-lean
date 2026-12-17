module

public import ANNS.ChapterIII.RealDifferentialExact
public import ANNS.ChapterIII.RealPoincare
public import ANNS.ChapterIII.RealDisplay

/-! # ANNS III.2.22. The real de Rham resolution for the given atlas -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

theorem locally_exact (k : ℕ) : P.LocallyExact k := by
  intro U v x hx
  obtain ⟨a,ha,e,hc⟩ := Display.convex_neighbourhood P hx
  let u : P.Inside U := ⟨a,e⟩
  have hv := v.val.property.2 u
  have hd : d (direction a.domain) (v.val.val u) = 0 :=
    congrArg (fun w : P.RealForms U (k+1+1) ↦ w.val u)
      (show P.realD U (k+1) v.val = 0 from v.property)
  obtain ⟨w,hw,hr,hp⟩ :=
    Radial.real_poincare (hc.starConvex (a.to_domain ha)) hv.1 hv.2 hd
  refine ⟨a.base,ha,e,a.realSection w hw hr,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext b
  change d (direction b.val.domain) (pull (b.val.substitution a b.property) w) =
    v.val.val ⟨b.val,b.property.trans e⟩
  rw [v.val.property.1 b.val a _ e b.property]
  refine ((b.val.substitution a b.property).pullForm_d w).symm.trans ?_
  rw [hp]
  rfl

theorem real_short_zero : P.constantSequence.ShortExact :=
  P.constant_short (P.locally_exact 0)

theorem real_short (k : ℕ) : (P.differentialSequence k).ShortExact :=
  P.differential_short (P.locally_exact k)


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
