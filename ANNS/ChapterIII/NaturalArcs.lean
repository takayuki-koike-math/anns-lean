module

public import ANNS.ChapterIII.NaturalOpposite

/-! # ANNS III.2.71–72. A test for meeting both germs via parametrized arcs -/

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

/-- Two parametrizations approach the same marked point and trace the two
opposite parametrizations of the singular curve. -/
structure Arcs (u : ∀ x, AnalyticAt ℂ φ x) (c : ℂ) (b : S ⟶ surface φ) (q : S.space) : Prop where
  center : b.val.base q = ν u c
  left : ∃ l : ℂ → S.space, Tendsto l (𝓝 c) (𝓝 q) ∧
    ∀ᶠ w in 𝓝 c, b.val.base (l w) = ν u w
  right : ∃ l : ℂ → S.space, Tendsto l (𝓝 c) (𝓝 q) ∧
    ∀ᶠ w in 𝓝 c, b.val.base (l w) = ν u (-w)

theorem Arcs.both {u : ∀ x, AnalyticAt ℂ φ x} (l : Arcs u c b q)
    (a : φ 0 ≠ 0) (e : c ≠ 0)
    (i : ∀ z, b.val.base z ∈ singular (surface φ))
    (v : Dense (b.val.base ⁻¹' D)ᶜ) :
    ∃ B C, Both D b q B C := by
  obtain ⟨ψ,r⟩ := root_exists e
  have h : point (b.val.base q) 0 = c^2 := by rw [l.center,value]; rfl
  have op := r.opposite (u := u)
  refine ⟨face φ ψ,face φ (-ψ),i,v,face_analytic u _ ?_,face_analytic u _ ?_,
    face_cover u r h,?_,?_⟩
  · rw [h]; exact r.analytic
  · rw [h]; exact r.analytic.neg
  · intro he
    obtain ⟨j,hj,m⟩ := l.right
    apply separate u a e
    filter_upwards [hj.eventually he,m,op] with w hw fw ow
    exact ow.1 (fw ▸ hw)
  intro he
  obtain ⟨j,hj,m⟩ := l.left
  apply separate u a e
  filter_upwards [hj.eventually he,m,op] with w hw fw ow
  exact ow.2 (fw ▸ hw)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
