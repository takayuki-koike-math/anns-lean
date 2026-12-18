module

public import ANNS.ChapterIII.IndependentSystem
public import ANNS.ChapterIII.LevelIdeal
public import ANNS.ChapterIII.SmoothContainment

/-! # ANNS III.2.52. Equality of tangent and Krull dimensions characterizes a smooth quotient -/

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

variable (J : DefiningIdeal (model D)) (q : J.base)

theorem tangent_bound (hf : J.FiniteAt q.val) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq) :
    localDim J.object q ≤ nullity q.val (germs s hq) ∧
      (localDim J.object q = nullity q.val (germs s hq) →
        ModeledAt J.object q (nullity q.val (germs s hq))) := by
  obtain ⟨r,f,he,ha,hv,hz,hm⟩ := subsystem s J q hq hs
  obtain ⟨a⟩ := level (p := q.val) ha hv hz he
  exact contained J q hf a.smooth a.finite (a.le _ ha hm)

theorem tangent_criterion (hf : J.FiniteAt q.val) (hq : q.val ∈ W)
    (hs : J.atPoint q.val = generatedAt (R := model D) s hq) :
    NonSingularAt J.object q ↔ localDim J.object q = nullity q.val (germs s hq) := by
  obtain ⟨h,e⟩ := tangent_bound s J q hf hq hs
  refine ⟨?_,fun he ↦ ⟨_,e he⟩⟩
  rintro ⟨d,hd⟩
  apply le_antisymm h
  rw [smooth hd]
  exact_mod_cast necessary J q (germs s hq) hs hd

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
