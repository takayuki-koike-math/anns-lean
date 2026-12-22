module

public import ANNS.ChapterIII.NaturalOffsets

/-! # ANNS III.2.71–72. The first base coordinate controls the entire maximal ideal after a link -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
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

abbrev maximal (R : LocRingSpC) (x : R.space) : Ideal (LocalRing R x) :=
  maximalIdeal (LocalRing R x)

theorem ambient_maximal (i : S ⟶ model Ω) (q : S.space)
    (s : Function.Surjective (Pullback.sharp i q)) :
    Ideal.map (Pullback.sharp i q) (Ideal.span (range (parameter (Ω := Ω) (i.val.base q)))) =
      maximal S q := by
  rw [← parameter_span]
  exact map_maximalIdeal_of_surjective _ s

theorem link_maximal (h : c ∈ O) (j : ℕ) :
    let g := link O c j
    let o := mark h j
    Ideal.map (Pullback.sharp g o) (maximal (testSpace O c (j+1)) (g.val.base o)) ≤
      Ideal.span {globalGerm (testSpace O c j) o (shift O c j c)} := by
  intro g o
  let i := up O c (j+1)
  let p : band O := (g ≫ i).val.base o
  have s : Function.Surjective (Pullback.sharp i (g.val.base o)) :=
    ClosedEmbedding.surjective (vanishing _ _).presentation _
  rw [← ambient_maximal i _ s,Ideal.map_map,← Pullback.sharp_comp,Ideal.map_span,Ideal.span_le]
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  rw [← offset_germ]
  refine Ideal.mem_span_singleton.mpr ?_
  obtain ⟨t,ht⟩ := link_offsets h j a
  exact ⟨globalGerm _ o t,(local_global (g ≫ i) o (offset p a)).trans
    ((congrArg (globalGerm _ o) ht).trans (map_mul _ _ _))⟩

theorem Expansion.link_image (l : Expansion u D O c (j+1) r₀) (e : c ≠ 0) :
    let g := link O c j
    let o := mark l.center j
    let f := g ≫ l.morphism
    let a := globalGerm (surface φ) (f.val.base o) (Sheets.difference φ c)
    Ideal.map (Pullback.sharp g o) (maximal (testSpace O c (j+1)) (g.val.base o)) ≤
      Ideal.span {Pullback.sharp f o a} := by
  intro g o f a
  refine (link_maximal l.center j).trans ?_
  rw [Ideal.span_le,singleton_subset_iff]
  refine Ideal.mem_span_singleton.mpr ?_
  have d : LocalCoordinates.pull f (Sheets.difference φ c) = shift O c j c * shift O c j (-c) := by
    change LocalCoordinates.pull (link O c j ≫ l.morphism) _ = _
    rw [l.commutes,l.lower.difference]
  have r : Pullback.sharp f o a =
      globalGerm _ o (shift O c j c) * globalGerm _ o (shift O c j (-c)) :=
    (local_global f o _).trans ((congrArg (globalGerm _ o) d).trans (map_mul _ _ _))
  rw [r]
  obtain ⟨a,ha⟩ := (unit_at_mark l.center e j).exists_right_inv
  exact ⟨a,by rw [mul_assoc,ha,mul_one]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
