module

public import ANNS.ChapterIII.SamuelLogOpen

/-! # ANNS III.2.71–72. Descending a logarithmic lift from a chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {J₀ : DefiningIdeal T}
open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion

theorem HasLiftAt.descend [LocallyRingedSpace.IsOpenImmersion ρ.val] {z : S.space}
    (h : HasLiftAt (ρ ≫ π) (extendIdeal ρ J₀) z)
    (v : Modules.Invertible J₀.asModule) : HasLiftAt π J₀ (ρ.val.base z) := by
  obtain ⟨a,e,t⟩ := h
  let g := openStalk ρ z
  have b : J₀.atPoint (ρ.val.base z) = Ideal.span {g.symm a} := by
    have l := congrArg (Ideal.map g.symm.toRingHom) e
    rw [extended_stalk,Ideal.map_map,Ideal.map_span,image_singleton] at l
    change Ideal.map (g.symm.toRingHom.comp g.toRingHom) _ = _ at l
    rw [show g.symm.toRingHom.comp g.toRingHom = RingHom.id _ from g.symm_comp,Ideal.map_id] at l
    exact l
  refine ⟨g.symm a,b,?_⟩
  have p : ∀ u, g.symm (constants S z u) = constants T (ρ.val.base z) u := by
    intro u
    apply g.injective
    rw [RingEquiv.apply_symm_apply]
    exact (compatible ρ _ u).symm
  have r := log_comp t (log_equiv g.symm p) (generator_regular v b)
  rw [mul_one,sharp_comp] at r
  have l : g.symm.toRingHom.comp ((Pullback.sharp ρ z).comp
      (Pullback.sharp π (ρ.val.base z))) = Pullback.sharp π (ρ.val.base z) := by
    ext a
    exact g.symm_apply_apply _
  rw [l] at r
  exact r

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
