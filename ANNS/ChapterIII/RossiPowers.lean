module

public import ANNS.ChapterIII.RossiPoint
public import Oka.ClosedQuotientMembership
public import Oka.IdealMapsExactSupport
public import Oka.TraceRadicalCofinality
public import Oka.IdealMapsCancel

/-! # ANNS III.2.188. Uniform comparison with powers of the reduced ideal and the quotient map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Rossi

open Set Filter Oka Oka.Grauert Oka.Transfer Oka.AnalyticSheaf Oka.Grauert.AnalyticSpace
open Oka.Stein Oka.Grauert.Serre Oka.Grauert.IdealFamily Oka.Grauert.StalkModule
open Oka.Grauert.ComplexStalk
open scoped Topology
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {f : X ⟶ Y} {E : Set Y}
variable {P : Ideals Y.R} {Q : Ideals X.R}

/-- The bound on the radical exponents is uniform along a compact zero set, even
    when the ambient analytic space is noncompact or nonreduced. -/
theorem uniform_power (l : Local Q) (k : IsCompact (zeros Q)) (r : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, power X.T (Components.along X.T (zeros Q)) μ ≤
      power X.T Q r := by
  have a : Local (Components.along X.T (zeros Q)) :=
    IdealFamily.analytic X.T X.atlas (l.analytic X.T X.atlas)
  let U (μ : ℕ) := {x : X | power X.T (Components.along X.T (zeros Q)) μ x ≤ power X.T Q r x}
  have o (μ) : IsOpen (U μ) :=
    ClosedQuotient.open_le _ (a.pow X.T μ) (ClosedQuotient.membership _ (l.pow X.T r))
  have u : Monotone U := fun _ _ d x hx => (power_le X.T _ d x).trans hx
  have cover : zeros Q ⊆ ⋃ μ, U μ := by
    intro x _
    have b : Components.along X.T (zeros Q) x ≤ radical X.T Q x := by
      rw [l.radical_eq X.T X.atlas]
    exact mem_iUnion.mpr ((TraceRadical.refines_iff x X.T X.atlas).mpr b r)
  obtain ⟨n,hn⟩ := k.elim_directed_cover U o cover u.directed_le
  refine ⟨n+1, Nat.succ_pos _, fun μ hμ x => ?_⟩
  by_cases t : x ∈ zeros Q
  · exact u (Nat.le_of_succ_le hμ) (hn t)
  · have t' : Q x = ⊤ := not_not.mp t
    let _ := StalkRing.ring X.T x
    change _ ≤ (Q x)^r
    rw [t', Ideal.top_pow]
    exact le_top

/-- The map to the larger quotient factors through the quotient by the smaller ideal. -/
theorem injective_of_le {J : Ideals X.R} {q : ℕ} (m : M.IsFiniteType) (l : Local Q)
    (w : J ≤ Q) (h : Function.Injective (Sheaf.H.map (Canonical.mapAb
      (proj X.scalars Q M)) q)) :
    Function.Injective (Sheaf.H.map (Canonical.mapAb (proj X.scalars J M)) q) := by
  intro x y e
  apply h
  have c := change_comm X.T X.scalars (𝟙 M) m l w
  rw [Category.id_comp] at c
  rw [← c, Canonical.mapAb, Functor.map_comp, Sheaf.H.map_comp_apply, Sheaf.H.map_comp_apply]
  exact congrArg _ e

end ANNS.ChapterIII.Rossi
