module

public import ANNS.ChapterIII.DolbeaultHarmonicIso
public import ANNS.ChapterIII.DolbeaultHodgeSummands

/-! # ANNS III.2.120. Hodge decomposition for the Dolbeault complex, including the zero-dimensional case -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)


theorem orthogonal_split :
    IsCompl (harmonic g h p q) (exactForms P p q ⊔ coexactForms g h p q) ∧
    Disjoint (exactForms P p q) (coexactForms g h p q) ∧
    Orthogonal g h p q (harmonic g h p q) (exactForms P p q) ∧
    Orthogonal g h p q (harmonic g h p q) (coexactForms g h p q) ∧
    Orthogonal g h p q (exactForms P p q) (coexactForms g h p q) := by
  let C := FormTopology.canonical P
  let T := dolComplex g h C p
  obtain ⟨ha,hb⟩ := FrechetHodge.direct_sum T q
    (LaplaceChart.box_regular g h C p) (finite_complex g h C p)
  rw [harmonic_eq g h C,exact_eq g h C,coexact_eq g h C]
  exact ⟨ha,hb,perpendicular g h C p q (FrechetHodge.harmonic_exact T q),
    perpendicular g h C p q (FrechetHodge.harmonic_coexact T q),
    perpendicular g h C p q (FrechetHodge.exact_coexact T q)⟩

/-- ANNS III.2.120. No Kähler hypothesis, and no auxiliary regularity input. -/
theorem theorem_2_120 :
    FiniteDimensional ℂ (harmonic g h p q) ∧
    IsCompl (harmonic g h p q) (exactForms P p q ⊔ coexactForms g h p q) ∧
    Disjoint (exactForms P p q) (coexactForms g h p q) ∧
    Orthogonal g h p q (harmonic g h p q) (exactForms P p q) ∧
    Orthogonal g h p q (harmonic g h p q) (coexactForms g h p q) ∧
    Orthogonal g h p q (exactForms P p q) (coexactForms g h p q) ∧
    ∀ u : Dol P p q, ∃! v, harmonicToClass g h p q v = u := by
  obtain ⟨ha,hb,hc,hd,he⟩ := orthogonal_split g h p q
  exact ⟨finite_harmonic g h p q,ha,hb,hc,hd,he,unique_harmonic g h p q⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem decompose (u : P.Form ⊤ p q) :
    ∃ v : harmonic g h p q, ∃ a w, u = v.val + previous P p q a + dagger g h p q w := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let C := FormTopology.canonical P
  obtain ⟨v,a,w,he⟩ := FrechetHodge.decomposition (dolComplex g h C p) q
    (LaplaceChart.box_regular g h C p) (finite_complex g h C p) u
  refine ⟨(harmonicIdentification g h C p q).symm v,a,w,?_⟩
  cases q <;> exact he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
