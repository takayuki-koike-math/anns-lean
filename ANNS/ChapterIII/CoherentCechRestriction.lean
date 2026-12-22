module

public import ANNS.ChapterIII.CoherentCechDifferential

/-! # III.2.173. Compactness of the restriction in each cochain degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology

/-- No covering assumption on the smaller family occurs. -/
structure Shrinking (U : ι → Opens X) (V : κ → Opens X) (r : Refines U V) : Prop where
  compact : ∀ i, IsCompact (closure (V i : Set X))
  inside : ∀ i, closure (V i : Set X) ⊆ U (r.index i)

variable {r : Refines U V} {q : ℕ}

theorem Shrinking.intersections (h : Shrinking U V r) (t : Fin (q+1) → κ) :
    IsCompact (closure (patch V t : Set X)) ∧
    closure (patch V t : Set X) ⊆ patch U (r.index ∘ t) := by
  have c (i : Fin (q+1)) : closure (patch V t : Set X) ⊆ closure (V (t i) : Set X) :=
    closure_mono (fun _ hx ↦ hx i)
  exact ⟨(h.compact (t 0)).of_isClosed_subset isClosed_closure (c 0),
    fun _ hx i ↦ h.inside (t i) (c i hx)⟩

theorem compact_restriction (M : SheafOfModules.{0} X.R) [Models M] [Finite κ]
    (h : Shrinking U V r) (q : ℕ) :
    IsCompactOperator (restriction M r q) := by
  apply compact_pi
  intro t
  let j := refine_le r t
  let p : Cochains M U q →L[ℂ] Sec M (patch U (r.index ∘ t)) :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun t : Fin (q+1) → ι ↦ Sec M (patch U t))
      (r.index ∘ t)
  exact ((structures M).compact_res Models.coherent j
    (h.intersections t).1 (h.intersections t).2).comp_clm p

abbrev Cycles (M : SheafOfModules.{0} X.R) [Models M] (U : ι → Opens X) (q : ℕ) :=
  (outgoing M U q).ker

abbrev boundaries (M : SheafOfModules.{0} X.R) [Models M] (U : ι → Opens X) (q : ℕ) :=
  boundary (incoming M U q) (outgoing M U q) (zero_composite M U q)

/-- The kernel modulo the range, with its quotient topology. -/
abbrev Classes (M : SheafOfModules.{0} X.R) [Models M] (U : ι → Opens X) (q : ℕ) :=
  Cohomology (incoming M U q) (outgoing M U q) (zero_composite M U q)

def onClasses (M : SheafOfModules.{0} X.R) [Models M] (r : Refines U V) (q : ℕ) :
    Classes M U q →L[ℂ] Classes M V q :=
  cohomologyMap _ _ (zero_composite M U q) _ _ (zero_composite M V q)
    _ _ _ (lower_square M r q) (square M r q)

end ANNS.ChapterIII.SectionTopology.Cech
