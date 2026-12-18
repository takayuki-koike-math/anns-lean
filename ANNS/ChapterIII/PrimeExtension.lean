module

public import ANNS.ChapterIII.ZeroDivisor

/-! # ANNS III.2.64. Every local prime factor belongs to a unique global zero component -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

theorem covered {Z : SetGerm R x} (h : IsComplexSpace R) (hz : Branches.Irreducible R x Z)
    {ι : Type} (E : ι → Set R.space) {S : Set ι} (hs : S.Finite)
    (ha : ∀ i, AnalyticSubset R (E i)) (he : Z ≤ setGerm R x (⋃ i ∈ S, E i)) :
    ∃ i ∈ S, Z ≤ setGerm R x (E i) := by
  have hb := fun i ↦ Branches.analytic_all.mp (ha i) x
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty] at he
    exact (hz.2.1 (bot_unique he)).elim
  | @insert i S _ hf ih =>
    rw [biUnion_insert,Branches.set_union] at he
    rcases hz.cover h (hb i) (Branches.finite_union h x E hf hb) he with hi | hi
    · exact ⟨i,mem_insert _ _,hi⟩
    obtain ⟨j,hj,he⟩ := ih hi
    exact ⟨j,mem_insert_of_mem _ hj,he⟩

theorem over_support (h : IsComplexSpace R) (L : Weil.Divisor R)
    {p : LocalRing R x} (hp : Prime p)
    (hd : (vanishing R (Weil.support L)).atPoint x ≤ Ideal.span {p}) :
    ∃ P ∈ Weil.through L x, LiesOn P p := by
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hz := Branches.irreducible_prime h hi
  have he : zeroGerm h (Ideal.span {p}) ≤ setGerm R x (Weil.support L) :=
    (Branches.zero_antitone h x hd).trans_eq
      (Branches.zero_germ_inverse h (Branches.analytic_all.mp (Weil.analytic_support h L) x))
  rw [setGerm_eq.mpr (Weil.support_near L x)] at he
  obtain ⟨P,hP,hl⟩ := covered h hz (fun P : PrimeSet R ↦ P.val) (Weil.finite_through L x)
    (fun P ↦ P.property.1) he
  have hh := Branches.germ_antitone x hl
  rw [theorem_2_37,hi.radical] at hh
  exact ⟨P,hP,hh⟩

theorem global_prime (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    {p : LocalRing R x} (hp : Prime p) (hd : p ∣ F.germ x) :
    ∃! P : PrimeSet R, LiesOn P p := by
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have he : (vanishing R (Weil.support (zeroDivisor h hf))).atPoint x ≤ Ideal.span {p} := by
    rw [support,zeros_ideal (example_2_31_i h)]
    exact (Ideal.radical_mono (Ideal.span_singleton_le_span_singleton.mpr hd)).trans hi.radical.le
  obtain ⟨P,_,hP⟩ := over_support (example_2_31_i h) _ hp he
  exact ⟨P,hP,fun _ hq ↦ local_unique h hp hq hP⟩

theorem local_amount (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    {p : LocalRing R x} (hp : Prime p) {P : PrimeSet R} (hl : LiesOn P p) :
    (zeroDivisor h hf).val P = (emultiplicity p (F.germ x)).toNat := by
  rw [prime_order (hyper h P) P.property.2.1 _ (point_mem hp hl) hp hl]
  rfl

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
