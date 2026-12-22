module

public import ANNS.ChapterIII.BumpStages
public import ANNS.ChapterIII.BumpTransition
public import ANNS.ChapterIII.BumpTheorem
public import ANNS.ChapterIII.SteinStrongComplete

/-! # ANNS III.2.158. Strongly 1-complete slices at every stage -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)
open ANNS.ChapterIII.Bumping.Support Filter
open scoped Topology ContDiff
variable (a : IsComplexManifold R)
open Plurisubharmonic
open Oka.Grauert
variable {L : Opens R.space}

abbrev functions (a : IsComplexManifold R) := ThickModel.functions (example_2_31_i a)

variable {a}

theorem strongly_of_definer {v : R.space → ℝ}
    (b : StrictDefiner (functions a) v U) : StronglyPseudoconvex a U := by
  intro x hx
  let q := a.chart.atlas.chart x
  have m : x ∈ q.e.source := a.chart.atlas.mem x
  have t := a.chart.atlas.admits_chart x
  let p := (Potentials.same_manifold a).symm.patch (t.patch m)
  let c : Coordinate (functions a) := ⟨q.dim,q.e,p.pres⟩
  have g := b.definer (a := c) hx m
  obtain ⟨d,r⟩ := c.strict_coord m (b.defines _ hx).2.1
  refine ⟨q,v ∘ q.e.symm,t,m,g.eqn,g.side,?_⟩
  intro z _ nz
  rw [Hypersurface.form_real_diag d,Complex.ofReal_re]
  have k := (Chain.strict_at d).mp r z nz
  rw [Chain.quad_real] at k
  exact k

theorem slice_complete (s : SteinOpen (functions a) U) :
    Exhaustion.StronglyOneComplete (Contraction.open_complex (example_2_31_i a) U) :=
  Exhaustion.complete_of_stein _ (Exceptional.native_stein
    (OpenPart.space (X := OkaSpace.analytic (example_2_31_i a)) U) s)

/-- All intermediate domains in III.2.158. The boundary neighbourhood
    L and the prescribed upper bound W for the enlargement may be chosen
    independently. The index j of a ball starts at zero. -/
structure Expansion (a : IsComplexManifold R) (U L W : Opens R.space)
    (N : ℕ) (Ω B : ℕ → Opens R.space) : Prop where
  first : Ω 0 = U
  last : closure (U : Set R.space) ⊆ Ω N
  cover : ∀ x ∈ frontier (U : Set R.space), ∃ j < N, x ∈ B j
  boundary : ∀ j ≤ N, StronglyPseudoconvex a (Ω j)
  compact : ∀ j ≤ N, IsCompact (closure (Ω j : Set R.space)) ∧
    closure (Ω j : Set R.space) ⊆ W
  connected : _root_.IsConnected (U : Set R.space) →
    ∀ j ≤ N, _root_.IsConnected (Ω j : Set R.space)
  ball : ∀ j < N, (∃ b : Region (functions a), B j = b.dom) ∧
    IsCompact (closure (B j : Set R.space)) ∧ closure (B j : Set R.space) ⊆ L
  formula : ∀ j < N, Ω (j+1) = Ω j ⊔ (Ω (j+1) ⊓ B j)
  stein : ∀ j < N, SteinOpen (functions a) (Ω j ⊓ B j) ∧
    SteinOpen (functions a) (Ω (j+1) ⊓ B j)

namespace Expansion
variable {N : ℕ} {Ω B : ℕ → Opens R.space} (e : Expansion a U L W N Ω B)

include e

theorem complete (j : ℕ) (hj : j < N) :
    Exhaustion.StronglyOneComplete (Contraction.open_complex (example_2_31_i a) (Ω j ⊓ B j)) ∧
    Exhaustion.StronglyOneComplete (Contraction.open_complex (example_2_31_i a) (Ω (j+1) ⊓ B j)) :=
  ⟨slice_complete (e.stein j hj).1,slice_complete (e.stein j hj).2⟩

theorem step (j : ℕ) (hj : j < N) : Bumped (functions a) (Ω j) (Ω (j+1)) :=
  Bumped.step (e.formula j hj) (e.stein j hj).2 (e.stein j hj).1

theorem all : Bumped (functions a) U (Ω N) := by
  rw [← e.first]
  exact Bumped.of_sequence Ω B N e.formula
    (fun j hj => (e.stein j hj).2) (fun j hj => (e.stein j hj).1)

end Expansion

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
