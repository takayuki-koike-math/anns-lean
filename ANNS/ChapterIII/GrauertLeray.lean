module

public import ANNS.ChapterIII.GrauertConvexity
public import ANNS.ChapterIII.CartanSpace
public import ANNS.ChapterIII.BumpCohomology

/-! # ANNS III.2.155–156. Coherent coefficients and arbitrary Leray coverings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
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

open ANNS.ChapterIII.Bumping.Support
open Contraction (sublevel)
open Exhaustion (Exhausts)
open Plurisubharmonic.Space
variable {v : R.space → ℝ} {a b c : ℝ} {q : ℕ}
open Exhaustion Contraction Oka.Grauert
variable {ι : Type} {B : ι → Opens R.space}
variable (r : IsComplexManifold R)

include r in
/-- Theorem III.2.155 with general coherent coefficients, together with A. -/
theorem complete_cartan (s : StronglyOneComplete h) (l : Coherent M) :
    Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  cartan h (stein_of_complete h r s) l

include r in
theorem complete_locally_free (s : StronglyOneComplete h)
    (l : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M) :
    Cartan.PositiveVanishing M :=
  (complete_cartan h r s (coherent_of_finite_locally_free
    (S := R.space.toRingedSpace) h.coherent l)).2

/-- Equality of the regular functions on all opens preserves Steinness.
    The structure sheaves may differ. -/
theorem change_functions {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {A D : Functions X}
    (a : Oka.Grauert.Atlas A) (e : SameFunctions A D) (s : IsStein D) : IsStein A := by
  apply (Oka.Grauert.Convexity.stein_iff a).mpr
  constructor
  · intro K k
    apply (s.convex K k).of_isClosed_subset (A.hull_closed K)
    intro x hx b l z
    obtain ⟨c,t⟩ := e.toLeft ⊤ b
    have y (j : X) : A.val c j = D.val b j := t ⟨j,trivial⟩
    rw [← y]
    exact hx c l (fun j p => (congrArg norm (y j)).trans_le (z j p))
  · intro x y i
    obtain ⟨b,j⟩ := s.separate x y i
    obtain ⟨c,t⟩ := e.toLeft ⊤ b
    have z (w : X) : A.val c w = D.val b w := t ⟨w,trivial⟩
    exact ⟨c,by rwa [z,z]⟩

theorem stein_on_open (s : SteinSpace (R.restrict U)) :
    SteinOpen (ThickModel.functions h) U := by
  let Z := OpenPart.space (X := OkaSpace.analytic h) U
  exact change_functions (X := Z) Z.atlas (Exhaustion.same Z)
    (SteinSpace.oka s (open_complex h U))

include h in
theorem stein_leray (l : Coherent M) (s : ∀ i, SteinSpace (R.restrict (B i)))
    (e : iSup B = ⊤) : Leray (CoherentCech.sheaf M) B :=
  Bumping.leray (X := OkaSpace.analytic h) (M := M) ((coherent_iff_oka M).mp l)
    (fun i => stein_on_open h (s i)) e

include r in
/-- No finiteness, countability or local finiteness of the cover is required. -/
theorem complete_leray (l : Coherent M)
    (s : ∀ i, StronglyOneComplete (open_complex h (B i))) (e : iSup B = ⊤) :
    Leray (CoherentCech.sheaf M) B :=
  stein_leray h l (fun i => stein_of_complete _ (example_2_3_open r (B i)) (s i)) e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

