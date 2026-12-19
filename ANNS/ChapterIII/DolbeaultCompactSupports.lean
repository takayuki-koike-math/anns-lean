module

public import ANNS.ChapterIII.DolbeaultCohomology
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # ANNS III.2.115. Compact support is vanishing on the complement of a compact set -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n) {P}

theorem compactA_iff (v : P.Form ⊤ p q) :
    v ∈ compactA P b p q ↔ ∃ L : Compacts X,
      P.restrictForm p q (show (⟨(L : Set X)ᶜ,L.isCompact.isClosed.isOpen_compl⟩ :
        Opens X) ≤ ⊤ from le_top) v = 0 := by
  let := b.charted
  let := b.real ∞
  exact (weightA P b p q).compact_iff v

theorem compactK_iff (v : P.CurrentForm ⊤ p q) :
    v ∈ compactK P b p q ↔ ∃ L : Compacts X,
      P.restrictCurrent p q (show (⟨(L : Set X)ᶜ,L.isCompact.isClosed.isOpen_compl⟩ :
        Opens X) ≤ ⊤ from le_top) v = 0 := by
  let := b.charted
  let := b.real ∞
  exact (weightK P b p q).compact_iff v

theorem embed_compact (v : P.Form ⊤ p q) :
    P.embedForm ⊤ p q v ∈ compactK P b p q ↔ v ∈ compactA P b p q := by
  rw [compactK_iff,compactA_iff]
  apply exists_congr
  intro L
  let T : Opens X := ⟨(L : Set X)ᶜ,L.isCompact.isClosed.isOpen_compl⟩
  change P.embedForm T p q (P.restrictForm p q (U := ⊤) (T := T) le_top v) = 0 ↔ _
  exact map_eq_zero_iff _ (P.embedForm_injective T p q)

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
