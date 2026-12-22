module

public import ANNS.ChapterIII.MonomialParameterMap

/-! # ANNS III.2.71–72. A stalkwise coordinate system for labelled hypersurfaces and a smooth center. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

structure LocalBasis (D : ι → Set R.space) (x : R.space) (d : ℕ) where
  dim : ModeledAt R x d
  param : Fin d → LocalRing R x
  gen : maximalIdeal (LocalRing R x) = Ideal.span (range param)
  slot : through D x ↪ Fin d
  equation : ∀ i : through D x,
    (vanishing R (D i.val)).atPoint x = Ideal.span {param (slot i)}

structure CenterBasis (D : ι → Set R.space) (Z : Set R.space)
    (x : R.space) (m r : ℕ) extends LocalBasis D x (m+r) where
  cut : (vanishing R Z).atPoint x = Ideal.span (range (param ∘ (Fin.natAdd m : Fin r → Fin (m+r))))

theorem from_parametrization (j : model Ω ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion j.val] (p : Ω) (hp : p.val = 0) :
    ∃ s : Fin m → LocalRing R (j.val.base p),
      maximalIdeal (LocalRing R (j.val.base p)) = Ideal.span (range s) ∧
      ∀ (W : Set R.space) {r : ℕ} (l : Fin r → Fin m),
        j.val.base ⁻¹' W = flat Ω l →
          (vanishing R W).atPoint (j.val.base p) = Ideal.span (range (s ∘ l)) := by
  let e := openStalk j p
  let s := e.symm ∘ parameter p
  have hs : localMap j p ∘ s = parameter p := funext fun i => e.apply_symm_apply _
  have inj := Function.LeftInverse.injective (g := Ideal.comap (localMap j p))
    (fun J => J.comap_map_of_bijective (localMap j p) e.bijective)
  refine ⟨s,inj ?_,fun W r l v => inj ?_⟩
  · rw [Ideal.map_span,← range_comp,hs,map_maximalIdeal_of_surjective (localMap j p) e.surjective]
    exact parameter_span p
  have t : p ∈ flat Ω l := fun i => congrFun hp _
  rw [AnalyticGeometry.map_open j W p,v,flat_ideal p t,Ideal.map_span,← range_comp,
    ← Function.comp_assoc,hs]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
