module

public import ANNS.ChapterIII.LocalBlowTailIso
public import ANNS.ChapterIII.LocalBlowSeriesFinite

/-! # ANNS III.2.71–72. A countable succession of towers with no changes off their prescribed supports -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

theorem no_changes (t : Tower π W) (a : ∀ x ∈ U, x ∉ W) : changes t U = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨j,b,rfl⟩
  apply b
  rcases t.stage j with h|⟨C,s,v⟩
  · exact iso_on h (fun _ _ c => c)
  exact iso_on s.over fun x hx l => a _ hx (v l)

theorem Series.disjoint (t : Series π W n) (a : ∀ x ∈ U, x ∉ W) :
    t.activeStages U = ∅ := by
  induction t with
  | one u => exact no_changes u a
  | @cons R G N π ψ W k t b ih =>
    rw [Series.activeStages,no_changes t a,ih (U := preOpen π U)
      (fun x hx l => a _ hx l),image_empty,union_empty]

/-- A decomposition of all transitions into ordered towers, even when
their number and the number of centers needed in a compact region are
not globally bounded. -/
structure Ordered (s : Stabilizing W) where
  start : Over (s.map 0) ∅
  length : ℕ → ℕ
  support : ∀ n, Set (s.space n).space
  subset : ∀ n, support n ⊆ (s.map n).val.base ⁻¹' W
  outside : ∀ n, ∀ x ∈ support n, (s.map n).val.base x ∉ s.region n
  analytic : ∀ n, AnalyticSubset (s.space n) (support n)
  steps : ∀ n, Series (s.edge n) (support n) (length n)

namespace Ordered
variable (o : Ordered s)

theorem dense (n : ℕ) : Dense (o.support n)ᶜ :=
  (s.initial n).modification.dense.mono (compl_subset_compl.mpr (o.subset n))

theorem transition (n : ℕ) : ModificationByCenters (s.edge n) (o.support n) :=
  (o.steps n).modification (o.analytic n) (o.dense n)

def stages (U : Opens R.space) : Set (ℕ × ℕ × ℕ) :=
  ⋃ j, Prod.mk j '' (o.steps j).activeStages (preOpen (s.map j) U)

theorem stable (u : U ≤ s.region n) :
    (o.steps n).activeStages (preOpen (s.map n) U) = ∅ :=
  (o.steps n).disjoint fun x hx v => o.outside n x v (u hx)

end Ordered

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
