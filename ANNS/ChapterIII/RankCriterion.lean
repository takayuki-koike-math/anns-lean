module

public import ANNS.ChapterIII.TangentDimension
public import ANNS.ChapterIII.RankEquations
public import ANNS.ChapterIII.ComponentTest

/-! # ANNS III.2.52. Formula (163) and the mixed-dimensional rank test -/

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

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Module

variable (s : Fin m → Sections (model D).space W)

open Components Reduction

variable (J : DefiningIdeal (model D)) (q : J.base)

/-- Only generation of the ideal stalk at this point is used. -/
theorem formula_163 (hf : J.FiniteAt q.val) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq)
    (hd : localDim J.object q = d) :
    NonSingularAt J.object q ↔ (matrix s q.val).rank = n - d := by
  rw [tangent_criterion s J q hf hq hs,hd]
  have h := (tangent_bound s J q hf hq hs).1
  rw [hd] at h
  have hn : d ≤ nullity q.val (germs s hq) := by exact_mod_cast h
  have he := rank_add_nullity s hq
  rw [Nat.cast_inj]
  omega

theorem component_criterion (h : IsComplexSpace J.object)
    (hf : J.FiniteAt q.val) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq)
    (i : pieces J.object) (hi : q ∈ family J.object i) (hd : componentDim J.object i = d) :
    q ∈ singular J.object ↔ (matrix s q.val).rank < n - d := by
  have he := rank_add_nullity s hq
  constructor
  · intro hq'
    have ht : localDim J.object q < nullity q.val (germs s hq) :=
      lt_of_le_of_ne (tangent_bound s J q hf hq hs).1
        (fun e ↦ hq' ((tangent_criterion s J q hf hq hs).mpr e))
    have hle := (maximum_components h q).2.2 ⟨i,hi,rfl⟩
    rw [hd] at hle
    have hlt : d < nullity q.val (germs s hq) := by exact_mod_cast hle.trans_lt ht
    omega
  intro hlt hr
  have hu := (SingularLocus.regular_dimension h hi hr).symm.trans hd
  exact hlt.ne ((formula_163 s J q hf hq hs hu).mp hr)

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
