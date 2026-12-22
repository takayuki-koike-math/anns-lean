module

public import ANNS.ChapterIII.NaturalFunctions

/-! # ANNS III.2.71–72. Divisibility of both pulled-back offsets by the first coordinate at the mark -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {ψ : ℂ → ℂ} {D : Set (surface φ).space} {b : S ⟶ surface φ}

variable {O : Opens ℂ} {j : ℕ} {w : ℂ} {r₀ : ℂ → ℂ}
variable {u : ∀ x, AnalyticAt ℂ φ x}

open LocalCoordinates

open StrictBlowup.Coordinates

theorem Expansion.difference (l : Expansion u D O c j r₀) :
    LocalCoordinates.pull l.morphism (Sheets.difference φ c) =
      shift O c j c * shift O c j (-c) := by
  apply section_ext (test_complex O c j) (test_reduced O c j)
  intro z
  rw [atPoint_pull,difference_value,l.position,parametrization,triple₀,map_mul,
    shift_value,shift_value]
  ring

theorem unit_at_mark (h : c ∈ O) (e : c ≠ 0) (j : ℕ) :
    IsUnit (globalGerm (testSpace O c j) (mark h j) (shift O c j (-c))) := by
  apply not_not.mp
  intro hn
  have a := ((testSpace O c j).germValue_eq_zero (mark h j)
    (globalGerm _ _ (shift O c j (-c)))).mpr hn
  change atPoint _ _ _ = 0 at a
  rw [shift_value,mark_coords,pair₀] at a
  exact e (by linear_combination (1/2 : ℂ) * a)

/-- Pull the ambient offset coordinates back along a link. -/
theorem link_offsets (h : c ∈ O) (j : ℕ) (i : Fin 2) :
    let f := link O c j ≫ up O c (j+1)
    ∃ s : Sections (testSpace O c j).space ⊤,
      LocalCoordinates.pull f (offset (f.val.base (mark h j)) i) = shift O c j c * s := by
  intro f
  have v (z : (testSpace O c j).space) :
      atPoint (testSpace O c j) z (LocalCoordinates.pull f (offset (f.val.base (mark h j)) i)) =
        (compressPoint c (coords z) - pair c 0) i := by
    rw [atPoint_pull]
    refine (value_offset _ _ _).trans ?_
    change (coords ((link O c j).val.base z) - coords ((link O c j).val.base (mark h j))) i = _
    rw [link_mark,mark_coords,link_coords]
  refine ⟨if i = 0 then 1 else variableAt O c j 1,?_⟩
  apply section_ext (test_complex O c j) (test_reduced O c j)
  intro z
  rw [v,map_mul,shift_value]
  fin_cases i
  · change coords z 0 - c = (coords z 0 - c) * atPoint _ z (if (0 : Fin 2) = 0 then 1 else _)
    simp
  change (coords z 0 - c) * coords z 1 - 0 =
    (coords z 0 - c) * atPoint _ z (if (1 : Fin 2) = 0 then 1 else _)
  rw [ite_eq_right one_ne_zero,variableAt_value,sub_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
