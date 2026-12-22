module

public import ANNS.ChapterIII.NaturalExpansionArcs

/-! # ANNS III.2.71–72. A prescribed high zero supplies a local expansion avoiding the thin part -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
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

/-- A prescribed lower bound for the multiplicity at the square of c. -/
def HighZero (φ : ℂ → ℂ) (c : ℂ) (j : ℕ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h (c^2) ∧
    ∀ᶠ x in 𝓝 (c^2), φ x = (x-c^2)^(j+1) * h x

theorem HighZero.factor (a : HighZero φ c j) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r c ∧ ∀ᶠ w in 𝓝 c, (w-c)^(j+1)*r w = w*φ (w^2) := by
  obtain ⟨h,v,b⟩ := a
  refine ⟨fun w => w * ((w+c)^(j+1) * h (w^2)),analyticAt_id.mul
    (((analyticAt_id.add analyticAt_const).pow _).mul (v.comp
      (f := fun w : ℂ => w^2) (analyticAt_id.pow _))),?_⟩
  filter_upwards [(Ramification.Square.analytic c).continuousAt.eventually b] with w hw
  change φ (w^2) = _ at hw
  rw [hw,Ramification.Square.sq,show w^2-c^2 = (w-c)*(w+c) by ring,mul_pow]
  ring

theorem HighZero.expansion (a : HighZero φ c j) (u : ∀ x, AnalyticAt ℂ φ x)
    (d : Thin (surface φ) D) : ∃ O r, Expansion u D O c j r := by
  obtain ⟨r,v,b⟩ := a.factor
  have k := eventually_nhdsWithin_iff.mp (pull_discrete u d c)
  have l := (continuous_neg.continuousAt (x := c)).eventually
    (eventually_nhdsWithin_iff.mp (pull_discrete u d (-c)))
  obtain ⟨V,i,p,h⟩ := mem_nhds_iff.mp (v.eventually_analyticAt.and (b.and (k.and l)))
  let O : Opens ℂ := ⟨V,p⟩
  refine ⟨O,r,h,fun _ hw => (i hw).1,fun _ hw => (i hw).2.1,?_⟩
  intro w hw e
  have t := (i hw).2.2
  exact ⟨t.1 e,t.2 (fun s => e (neg_injective (show -w = -c from s)))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
