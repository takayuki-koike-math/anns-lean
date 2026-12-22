module

public import ANNS.ChapterIII.SyncContainmentLocus

/-! # ANNS III.2.71–72. Analytic superlevel sets of the nilpotence exponent -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

/-- Points at which an exponent m fails. At m = 0 this is the support. -/
def excess (A : DefiningIdeal R) (m : ℕ) : Set R.space := {x | ¬ BoundAt A x m}

theorem excess_zero (A : DefiningIdeal R) : excess A 0 = A.support := by
  ext x
  simp only [excess,mem_ofPred_eq,bound_zero,not_not]

theorem excess_mono (A : DefiningIdeal R) : Antitone (excess A) :=
  fun _ _ h _ b e => b (e.mono h)

theorem excess_support (A : DefiningIdeal R) (m : ℕ) : excess A m ⊆ A.support :=
  (excess_mono A (Nat.zero_le m)).trans (excess_zero A).le

theorem bound_some (h : IsComplexSpace R) (A : DefiningIdeal R) (x : R.space) :
    ∃ m, BoundAt A x m := by
  let _ := h.noetherian x
  exact (A.atPoint x).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)

theorem excess_analytic (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (m : ℕ) : AnalyticSubset R (excess A m) := by
  let B : FiniteIdeal R := ⟨radical A,(Reduction.radical_coherent A h f).1⟩
  have e : excess A m = {y | ¬ (B ^ m).atPoint y ≤ A.atPoint y} := by
    ext y
    rw [excess,mem_ofPred_eq,mem_ofPred_eq,BoundAt,FiniteIdeal.pow_at]
    change _ ↔ ¬ (radical A).atPoint y ^ m ≤ A.atPoint y
    rw [radical_stalk]
  rw [e]
  exact PrincipalTest.analytic_noncontainment h (B ^ m).finite f

theorem bound_near (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    {m : ℕ} (b : BoundAt A x m) : ∀ᶠ y in 𝓝 x, BoundAt A y m :=
  ((analytic_closed (excess_analytic h f m)).isOpen_compl.eventually_mem
    (show x ∈ (excess A m)ᶜ from fun k => k b)).mono fun _ y => not_not.mp y

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
