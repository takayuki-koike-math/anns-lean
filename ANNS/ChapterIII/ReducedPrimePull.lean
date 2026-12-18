module

public import ANNS.ChapterIII.SinglePrimeDivisor
public import ANNS.ChapterIII.PrimeExtension
public import ANNS.ChapterIII.DivisorRestriction

/-! # ANNS III.2.68. Recognize a restricted prime Weil divisor from a reduced local equation on a smooth open. -/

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

open LocalEquation Along
variable {F : Family R}

/-- A reduced local equation has multiplicity one on every component of its zero set. -/
theorem amount_one_of_squarefree (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hs : ∀ x ∈ zeros F, Squarefree (F.germ x)) (P : PrimeSet R)
    (he : P.val ∈ Components.components R (zeros F)) : amount F P = 1 := by
  have hn := (amount_component h hf P).mpr he
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  obtain ⟨p,hp,hl⟩ := exists_local_prime h hx
  have eq : amount F P = ((emultiplicity p (F.germ x)).toNat : ℤ) :=
    local_amount h hf hp hl
  have hd : p ∣ F.germ x := by
    by_contra ht
    rw [eq,emultiplicity_eq_zero.mpr ht] at hn
    exact hn rfl
  rw [eq,emult_one (hs x (he.1.2.2 hx)) hp hd]
  rfl

theorem restrict_single_of_squarefree (i : R ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion i.val] (h : IsComplexManifold R)
    (k : IsComplexSpace T) (hf : NonvanishingGerms F) (P : PrimeSet T)
    (he : zeros F = i.val.base ⁻¹' P.val) (hs : ∀ x ∈ zeros F, Squarefree (F.germ x)) :
    Weil.restrict i (example_2_31_i h) (single P) = zeroDivisor h hf := by
  apply Weil.ext
  intro Q
  change Weil.coefficient i (single P) Q = amount F Q
  by_cases ho : Weil.Over i Q P
  · rw [Weil.coefficient_eq i (example_2_31_i h) k _ ho,single_apply,ite_eq_left rfl]
    exact (amount_one_of_squarefree h hf hs Q (by rw [he];exact ho)).symm
  have hz : amount F Q = 0 := by
    by_contra hn
    have hc := (amount_component h hf Q).mp hn
    rw [he] at hc
    exact ho hc
  rw [hz,Weil.coefficient]
  split
  next hq =>
    rw [single_apply]
    have hn : hq.choose ≠ P := fun e ↦ ho (e ▸ hq.choose_spec)
    exact ite_eq_right hn
  next => rfl

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
