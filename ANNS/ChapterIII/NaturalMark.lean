module

public import ANNS.ChapterIII.NaturalTestSpace

/-! # ANNS III.2.71–72. The common point and the two approaching arcs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 715000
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

def make (hw : w ∈ O) {y : ℂ} (hy : y^2 = ((w-c)^(j+1))^2) :
    (testSpace O c j).space :=
  (⟨⟨pair w y,hw⟩,(support_vanishing (shape_analytic O c j)).ge hy⟩ :
    (vanishing (model (band O)) (shape O c j)).base)

def mark (h : c ∈ O) (j : ℕ) : (testSpace O c j).space :=
  make (c := c) (j := j) (y := 0) h (by simp)

theorem mark_coords (h : c ∈ O) (j : ℕ) : coords (mark h j) = pair c 0 := rfl

theorem mark_unique (h : c ∈ O) {z : (testSpace O c j).space}
    (e : coords z 0 = c) : z = mark h j := by
  have a := side z
  simp [e] at a
  apply coords_inj
  exact (pair_eta _).symm.trans (by rw [a,e,mark_coords])

/-- An arc extended arbitrarily outside the chosen open set. -/
def arc (h : c ∈ O) (j : ℕ) {s : ℂ} (hs : s^2 = 1) (t : ℂ) :
    (testSpace O c j).space :=
  if hw : t ∈ O then
    make (c := c) (j := j) (y := s*(t-c)^(j+1)) hw (by rw [mul_pow,hs,one_mul])
  else mark h j

theorem arc_coords (h : c ∈ O) (j : ℕ) {s : ℂ} (hs : s^2 = 1) (hw : w ∈ O) :
    coords (arc h j hs w) = pair w (s*(w-c)^(j+1)) := by
  rw [arc,dite_eq_left hw]
  rfl

theorem arc_tendsto (h : c ∈ O) (j : ℕ) {s : ℂ} (hs : s^2 = 1) :
    Tendsto (arc h j hs) (𝓝 c) (𝓝 (mark h j)) := by
  have a : Continuous (fun w : ℂ => pair w (s*(w-c)^(j+1))) :=
    continuous_iff_continuousAt.mpr fun w =>
      (pair_analytic (analyticAt_id (𝕜 := ℂ)) (analyticAt_const.mul
        ((analyticAt_id.sub analyticAt_const).pow _))).continuousAt
  have t : Tendsto (coords ∘ arc h j hs) (𝓝 c) (𝓝 (coords (mark h j))) := by
    have u := a.continuousAt (x := c)
    rw [ContinuousAt] at u
    simp only [sub_self,zero_pow (by omega : j+1 ≠ 0),mul_zero] at u
    exact u.congr' ((O.isOpen.eventually_mem h).mono fun _ hw => (arc_coords h j hs hw).symm)
  exact tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
