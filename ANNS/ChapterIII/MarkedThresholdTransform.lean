module

public import ANNS.ChapterIII.MarkedThresholdIdeal

/-! # ANNS III.2.71–72. Exact factorization and controlled transform along an eligible stratum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]

theorem divide_prod {P : Type} [CommMonoid P] (f : Option ι → P)
    (v : m ≤ ∑ i ∈ C, u i) :
    (∏ j, f j ^ Monomial.raise C u j) =
      f none ^ m * ∏ j, f j ^ divideAt C u m j := by
  have e : Monomial.raise C u none = m + divideAt C u m none := by
    rw [Monomial.raise,divideAt]
    omega
  rw [Fintype.prod_option,Fintype.prod_option,← mul_assoc,← pow_add,e]
  rfl

theorem transform (h : Boundary D) (hc : C.Nonempty)
    (b : Stage π (stratum D C)) (v : m ≤ ∑ i ∈ C, u i) :
    (single h u).up b (along h hc v) = single (h.up hc b) (divideAt C u m) := by
  apply FiniteIdeal.up_eq
  intro y
  rw [FiniteIdeal.pull_at,stalk,h.pull_term hc b,stalk,exceptional_reduced b h.manifold]
  exact divide_prod (branch (upstairs π D C) y) v

theorem restricted (h : Boundary D) (u : ι → ℕ) (f : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion f.val] :
    (single h u).pull f = single (h.restrict f) u := by
  apply FiniteIdeal.ext
  intro y
  exact congrArg (fun I : DefiningIdeal T => I.atPoint y)
    (h.system_open (fun _ : Unit => u) f)

theorem invertible (h : Boundary D) (u : ι → ℕ) :
    Modules.Invertible (single h u).ideal.asModule := by
  apply invertible_of_principal_stalks h.manifold (single h u).finite (dense h u)
  intro p
  change ((single h u).atPoint p).IsPrincipal
  rw [stalk]
  exact h.term_principal p u

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
