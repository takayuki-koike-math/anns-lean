module

public import ANNS.ChapterIII.LocalBlowHigher
public import ANNS.ChapterIII.ClosedAnalyticImage

/-! # ANNS III.2.71–72. The iterated singular sets extend every branch depth across exceptional loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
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
open Monomial.Separation
open Monomial Monomial.LocalCrossing Monomial.Depth
open Branches ANNS.ChapterIII.Coherence
variable {x : R.space} {y : T.space}
variable {D : ι → Set R.space} {a c : Finset ι}
variable {J : DefiningIdeal R}

/-- Start at the singular locus of the space and then use reduced
analytic structures at every iteration. -/
def iterSing (R : LocRingSpC) : ℕ → Set R.space
  | 0 => singular R
  | n+1 => singularPart R (iterSing R n)

theorem iterSing_analytic (h : IsComplexSpace R) (n : ℕ) :
    AnalyticSubset R (iterSing R n) := by
  induction n with
  | zero => exact SingularLocus.analytic h
  | succ n ih =>
    exact IdealComparison.image_analytic _ _ (theorem_2_163 h ih).1
      (SingularLocus.analytic (canonical h ih).2.1)

theorem iterSing_anti (h : IsComplexSpace R) : Antitone (iterSing R) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [iterSing,parts (iterSing_analytic h n)]
  exact sdiff_subset

theorem iterSing_sub (h : IsComplexSpace R) (n : ℕ) : iterSing R n ⊆ singular R :=
  iterSing_anti h (Nat.zero_le n)

theorem singularPart_open (w : AnalyticSubset R W)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    i.val.base ⁻¹' singularPart R W = singularPart T (i.val.base ⁻¹' W) := by
  rw [parts w,parts (analytic_preimage w i),preimage_sdiff]
  apply congrArg (fun B => i.val.base ⁻¹' W \ B)
  ext x
  rw [mem_preimage,SmoothLocus.regularPart_iff,SmoothLocus.regularPart_iff]
  exact exists_congr fun _ => SmoothLocus.open_iff i W

theorem iterSing_open (h : IsComplexSpace R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (n : ℕ) :
    i.val.base ⁻¹' iterSing R n = iterSing T n := by
  induction n with
  | zero => exact SingularLocus.preimage_open i
  | succ n ih => rw [iterSing,singularPart_open (iterSing_analytic h n),ih,iterSing]

/-- On any normal crossing space these intrinsic analytic sets
recover the strata defined by the number of local branches. -/
theorem iterSing_eq (g : NC R) (h : IsComplexSpace R) (n : ℕ) :
    iterSing R n = atLeast R (n+2) := by
  induction n with
  | zero => exact (Charts.two g h).symm
  | succ n ih => rw [iterSing,ih,singular_at_depth g h (by omega : 0 < n+2)]

theorem iterSing_on (h : IsComplexSpace R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (g : NC T) (n : ℕ) :
    i.val.base ⁻¹' iterSing R n = atLeast T (n+2) :=
  (iterSing_open h i n).trans (iterSing_eq g (space_out i h) n)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
