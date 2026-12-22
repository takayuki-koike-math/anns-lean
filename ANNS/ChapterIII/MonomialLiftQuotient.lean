module

public import ANNS.ChapterIII.MonomialLiftLast

/-! # ANNS III.2.71–72. Recovering ambient ideals from a hypersurface quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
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

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

open SurfaceDescent
variable {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    {J : Ideal O} {V : Set M.ideal.object.space}

theorem recover_ideal {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {z : A} (hz : RingHom.ker f = Ideal.span {z})
    (s : Fin n → A) (I : Ideal A) (v : RingHom.ker f ≤ I)
    (e : Ideal.map f I = Ideal.span (range (f ∘ s))) :
    I = Ideal.span (range s) ⊔ Ideal.span {z} := by
  rw [range_comp,← Ideal.map_span] at e
  have t := congrArg (Ideal.comap f) e
  rw [Ideal.comap_map_of_surjective _ hf,Ideal.comap_map_of_surjective _ hf,
    ← RingHom.ker_eq_comap_bot,sup_eq_left.mpr v,hz] at t
  exact t

theorem lift_maximal_ideal (f : O →+* O') (hf : Function.Surjective f)
    {z : O} (hz : RingHom.ker f = Ideal.span {z}) (s : Fin n → O)
    (e : maximalIdeal O' = Ideal.span (range (f ∘ s))) :
    maximalIdeal O = Ideal.span (range (appendParameter s z)) := by
  rw [span_append]
  let := IsLocalHom.of_surjective f hf
  apply recover_ideal f hf hz
  · rw [RingHom.ker_eq_comap_bot,← maximalIdeal_comap f]
    exact Ideal.comap_mono bot_le
  rw [map_maximalIdeal_of_surjective f hf]
  exact e

theorem closed_image_equation (I : DefiningIdeal R) (V : Set I.object.space) (p : I.base) :
    Ideal.map (I.germRestrict p)
      ((vanishing R (I.inclusionMap.val.base '' V)).atPoint p.val) =
    (vanishing I.object V).atPoint p := by
  have t := closed_center I.presentation (image_subset_range I.inclusionMap.val.base V)
  rw [Set.preimage_image_eq _ I.inclusion_closed.injective] at t
  have e := congrArg (fun J : DefiningIdeal I.object => J.atPoint p) t
  change (extendIdeal I.inclusionMap (vanishing R (I.inclusionMap.val.base '' V))).atPoint p = _ at e
  rw [extended_stalk] at e
  exact e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
