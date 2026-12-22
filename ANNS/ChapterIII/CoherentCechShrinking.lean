module

public import ANNS.ChapterIII.CoherentCechClasses
public import ANNS.ChapterIII.LocallyFreeCoherence
public import ANNS.ChapterIII.SpaceCoherence

/-! # ANNS III.2.173 and III.2.122. Compact shrinking for the original ANNS coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens R.space} {V : κ → Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)

abbrev models : Cech.Models (X := OkaSpace.analytic h) M :=
  ⟨(coherent_iff_oka M).mp m⟩

abbrev sheaf (M : SheafOfModules.{0} (structureSheaf R)) :=
  (SheafOfModules.toSheaf (structureSheaf R)).obj M

abbrev Classes (U : ι → Opens R.space) (q : ℕ) :=
  let _ := models h m
  Cech.Classes (X := OkaSpace.analytic h) M U q

abbrev ordered (U : ι → Opens R.space) (q : ℕ) :
    Classes h m U q ≃+ H (sheaf M).obj U q :=
  let _ := models h m
  Cech.ordered (X := OkaSpace.analytic h) M U q

abbrev topology (U : ι → Opens R.space) (q : ℕ) : TopologicalSpace (Classes h m U q) :=
  let _ := models h m
  Cech.classTopology (X := OkaSpace.analytic h) M U q

abbrev scalars (U : ι → Opens R.space) (q : ℕ) : Module ℂ (Classes h m U q) :=
  let _ := models h m
  Cech.classScalars (X := OkaSpace.analytic h) M U q

abbrev restriction (r : Refinement (X := TopCat.of R.space) U V) (q : ℕ) :=
  let _ := models h m
  Cech.onClasses (X := OkaSpace.analytic h) M r q

theorem natural (r : Refinement (X := TopCat.of R.space) U V) (q : ℕ) (a : Classes h m U q) :
    ordered h m V q (restriction h m r q a) = onH (sheaf M).obj r q (ordered h m U q a) := by
  let _ := models h m
  exact Cech.natural (X := OkaSpace.analytic h) M r q a

/-- An arbitrary finite refinement. Neither family has to cover the ambient space. -/
theorem shrinking [Finite ι] [Finite κ] (r : Refinement (X := TopCat.of R.space) U V)
    (c : ∀ j, IsCompact (closure (V j : Set R.space)))
    (k : ∀ j, closure (V j : Set R.space) ⊆ U (r.index j)) (q : ℕ)
    (s : Function.Surjective (onH (sheaf M).obj r q)) :
    let _ := models h m
    let _ := topology h m V q
    let _ := scalars h m V q
    FiniteDimensional ℂ (Classes h m V q) ∧ T2Space (Classes h m V q) ∧
      Cech.closedBoundaries (X := OkaSpace.analytic h) M V q := by
  let _ := models h m
  exact Cech.shrinking (X := OkaSpace.analytic h) M r ⟨c,k⟩ q s

variable {W : ι → Opens R.space}

abbrev subfamily (k : ∀ j, closure (W j : Set R.space) ⊆ U j) :
    Refinement (X := TopCat.of R.space) U W :=
  ⟨id,fun j _ hx ↦ k j (subset_closure hx)⟩

/-- III.2.173, including q = 0 and a shrinking that does not cover. -/
theorem same_index [Finite ι]
    (c : ∀ j, IsCompact (closure (W j : Set R.space)))
    (k : ∀ j, closure (W j : Set R.space) ⊆ U j) (q : ℕ)
    (s : Function.Surjective (onH (sheaf M).obj (subfamily k) q)) :
    let _ := topology h m W q
    let _ := scalars h m W q
    FiniteDimensional ℂ (Classes h m W q) ∧ T2Space (Classes h m W q) :=
  ⟨(shrinking h m (subfamily k) c k q s).1,(shrinking h m (subfamily k) c k q s).2.1⟩

/-- III.2.122. The argument works also on a nonreduced base. -/
theorem locally_free [Finite ι] (l : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M)
    (c : ∀ j, IsCompact (closure (W j : Set R.space)))
    (k : ∀ j, closure (W j : Set R.space) ⊆ U j) (q : ℕ)
    (s : Function.Surjective (onH (sheaf M).obj (subfamily k) q)) :
    let d := coherent_of_finite_locally_free (S := R.space.toRingedSpace) h.coherent l
    let _ := topology h d W q
    let _ := scalars h d W q
    FiniteDimensional ℂ (Classes h d W q) ∧ T2Space (Classes h d W q) :=
  same_index h (coherent_of_finite_locally_free (S := R.space.toRingedSpace) h.coherent l) c k q s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech

