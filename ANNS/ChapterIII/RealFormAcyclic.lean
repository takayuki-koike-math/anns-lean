module

public import ANNS.ChapterIII.RealCechPrimitive
public import ANNS.ChapterII.ContinuousCechAcyclic

/-! # ANNS III.2.22. Vanishing in positive degrees by a smooth partition and II.3.79 -/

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

variable [T2Space X] [ParacompactSpace X]

theorem real_cech_vanish {ι : Type} {Q : ι → Opens X} (hQ : iSup Q = ⊤)
    (z : Hc (P.realSheaf k) Q (n+1)) : z = 0 := by
  obtain ⟨w⟩ := P.cutoffs Q hQ
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  exact (cl_zero_iff c hc).mpr
    ⟨RealCech.primitive w c,RealCech.d_primitive w c hc⟩

theorem real_acyclic (z : Hs (P.realSheaf k) (n+1)) : z = 0 := by
  obtain ⟨a,rfl⟩ := (global_bijective (P.realSheaf k) (n+1)).2 z
  obtain ⟨D,b,rfl⟩ := global_rep (P.realSheaf k) (n+1) a
  rw [global_apply,P.real_cech_vanish D.total b,map_zero]


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
