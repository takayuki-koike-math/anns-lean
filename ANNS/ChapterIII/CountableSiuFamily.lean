module

public import ANNS.ChapterIII.GenericLelongValue
public import ANNS.ChapterIII.ResidualDimension

/-! # ANNS III.2.103. A canonical at most countable family, locally finite above each positive threshold -/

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

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

open Components

def divisorial (h : IsComplexManifold R) (S : Global h.chart.atlas) (P : Component R) :=
  weight (currentNumber S) P

def primes (h : IsComplexManifold R) (S : Global h.chart.atlas) :=
  {P : Component R | 0 < divisorial h S P}

theorem component (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S : Global h.chart.atlas) (hc : 0 < c) :
    P.val ∈ components R (level S c) ↔ c ≤ divisorial h S P :=
  (component_iff (h := h) a (level_interior a hn S hc)).trans
    (weight_iff (number_nonneg a hn S)).symm

theorem primes_iff (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S : Global h.chart.atlas) :
    P ∈ primes h S ↔ ∃ c : ℝ,0 < c ∧ P.val ∈ components R (level S c) := by
  refine ⟨fun hp ↦ ⟨_,hp,(component h a hn S hp).mpr le_rfl⟩,?_⟩
  rintro ⟨c,hc,hp⟩
  exact hc.trans_le ((component h a hn S hc).mp hp)

theorem layers_finite (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    {S : Global h.chart.atlas} (ha : AnalyticLevels R (currentNumber S)) (hc : 0 < c) :
    LocallyFinite fun i : {P : Component R // c ≤ divisorial h S P} ↦ i.val.val := by
  let f : {P : Component R // c ≤ divisorial h S P} →
      {P : Component R // P.val ⊆ level S c} :=
    fun i ↦ ⟨i.val,(weight_iff (number_nonneg a hn S)).mp i.property⟩
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (congrArg
    (fun i : {P : Component R // P.val ⊆ level S c} ↦ i.val) he)
  exact (prime_finite (h := h) a (ha _ hc) (level_interior a hn S hc)).comp_injective hi

theorem primes_countable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S : Global h.chart.atlas) (ha : AnalyticLevels R (currentNumber S)) :
    (primes h S).Countable := by
  let c : ℕ → ℝ := fun j ↦ 1 / ((j:ℝ)+1)
  have hc (j : ℕ) : 0 < c j := by unfold c; positivity
  have ht : (⋃ j : ℕ,{P : Component R | P.val ⊆ level S (c j)}).Countable :=
    countable_iUnion fun j ↦ prime_countable (h := h) a (ha _ (hc j))
      (level_interior a hn S (hc j))
  apply ht.mono
  intro P hp
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < divisorial h S P from hp)
  exact mem_iUnion.mpr ⟨j,(weight_iff (number_nonneg a hn S)).mp hj.le⟩

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
