module

public import ANNS.ChapterIII.MarkedStageTransport

/-! # ANNS III.2.71–72. Transporting permissible centres by an isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}

theorem smooth_pull (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (w : Smooth R Z) : Smooth S (i.val.base ⁻¹' Z) := by
  refine ⟨analytic_preimage w.1 i,?_⟩
  intro x hx
  obtain ⟨d,u⟩ := w.2 _ hx
  exact ⟨d,(SmoothLocus.open_iff i Z).mp u⟩

theorem move_centre (e : S ≅ R) (v : G = A.pull e.hom)
    (t : Stage q W) (u : AlongCenter G.ideal W n) :
    ∃ Z : Set R.space, W = e.hom.val.base ⁻¹' Z ∧ Smooth R Z ∧
      Dense Zᶜ ∧ AlongCenter A.ideal Z n := by
  let _ : LocallyRingedSpace.IsOpenImmersion e.inv.val := iso_open e.symm
  refine ⟨e.inv.val.base ⁻¹' W,?_,smooth_pull e.inv t.smooth,?_,?_⟩
  · ext x
    change x ∈ W ↔ (e.hom ≫ e.inv).val.base x ∈ W
    rw [e.hom_inv_id]
    rfl
  · rw [← preimage_compl]
    exact dense_open e.inv t.over.downstairs
  subst G
  have h : AlongCenter ((A.pull e.hom).pull e.inv).ideal (e.inv.val.base ⁻¹' W) n :=
    u.restrict e.inv
  rwa [← FiniteIdeal.pull_comp,e.inv_hom_id,A.pull_id] at h

theorem route_id (h : IsComplexManifold R) :
    ∃ r : Route (𝟙 R) 0, r.Unrestricted ∧ ∀ A : FiniteIdeal R, ∀ n, r.Follow A n A := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  refine ⟨.chart (𝟙 R),iso_over (example_2_31_i h) (example_2_31_i h)
    (Components.manifold_reduced h) (Components.manifold_reduced h) (Iso.refl R),?_⟩
  exact fun A _ => A.pull_id.symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
