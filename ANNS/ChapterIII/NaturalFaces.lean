module

public import ANNS.ChapterIII.NaturalScattered
public import ANNS.ChapterIII.SquareRamification

/-! # ANNS III.2.71–72. The two local branches away from a zero of the first coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000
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

/-- At a nonzero parameter we may choose either inverse of the square. -/
structure Root (c : ℂ) (ψ : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ ψ (c^2)
  left : ∀ᶠ w in 𝓝 c, ψ (w^2) = w
  right : ∀ᶠ x in 𝓝 (c^2), ψ x ^ 2 = x

theorem root_exists (h : c ≠ 0) : ∃ ψ, Root c ψ := by
  obtain ⟨_,ψ,v,a,e⟩ := Ramification.Square.off_zero h
  exact ⟨ψ,line_good.mp (line_iff.mp v),a,e⟩

def face (φ ψ : ℂ → ℂ) : Set (surface φ).space :=
  {p | point p 1 = ψ (point p 0) * φ (point p 0)}

theorem face_analytic (u : ∀ x, AnalyticAt ℂ φ x)
    (z : (surface φ).space) (a : AnalyticAt ℂ ψ (point z 0)) :
    Branches.Analytic (surface φ) z (setGerm (surface φ) z (face φ ψ)) := by
  let W : Set (H 3) := {p | p 1 = ψ (p 0) * φ (p 0)}
  refine Branches.Analytic.preimage (T := affine 3) (E := W) (position φ) ?_
  refine of_good_single (L := Atlas.plain 3)
    (g := fun p => p 1 - ψ (p 0) * φ (p 0)) ?_ (Eventually.of_forall fun _ => sub_eq_zero.symm)
  exact plain_iff.mpr ((projection 1 (point z)).sub
    ((a.comp (f := fun p : H 3 => p 0) (projection 0 (point z))).mul ((u _).comp (projection 0 (point z)))))

theorem face_cover (u : ∀ x, AnalyticAt ℂ φ x) (r : Root c ψ)
    {z : (surface φ).space} (h : point z 0 = c^2) :
    ∀ᶠ p in 𝓝 z, p ∈ singular (surface φ) → p ∈ face φ ψ ∪ face φ (-ψ) := by
  have a : Continuous (fun p : (surface φ).space => point p 0) :=
    (continuous_apply (0 : Fin 3)).comp point_cont
  have e : Tendsto (fun p => point p 0) (𝓝 z) (𝓝 (c^2)) := h ▸ a.continuousAt
  filter_upwards [e.eventually r.right] with p hp hs
  have l := ((singular_iff u p).mp hs).2
  have d : point p 1 ^ 2 = (ψ (point p 0) * φ (point p 0)) ^ 2 := by
    rw [mul_pow,hp,l]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp d).imp id
    (fun e => e.trans (neg_mul _ _).symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
