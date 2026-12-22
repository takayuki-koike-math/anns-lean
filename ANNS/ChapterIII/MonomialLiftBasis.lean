module

public import ANNS.ChapterIII.MonomialLiftNormal

/-! # ANNS III.2.71–72. A coordinate system upstairs for the image of an adapted center on a divisor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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

theorem CenterBasis.ambient [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (q : M.ideal.base)
    (a : CenterBasis (inverse M.ideal.inclusionMap D) V q m r) :
    Nonempty (CenterBasis (augmented M.ideal.support D) (M.ideal.inclusionMap.val.base '' V)
      q.val m (r+1)) := by
  let := M.ideal.local_stalk q
  obtain ⟨s,hs,v⟩ := b.lift_labels w q a.toLocalBasis
  obtain ⟨z,_,hz⟩ := (line_iff.mpr w.invertible).generator q.val
  have e : RingHom.ker (M.ideal.germRestrict q) = Ideal.span {z} :=
    (M.ideal.germRestrict_ker q).trans hz
  have h : maximalIdeal (M.ideal.presheaf.stalk q) =
      Ideal.span (range (M.ideal.germRestrict q ∘ s)) := by
    rw [hs]
    exact a.gen
  have p : (vanishing R M.ideal.support).atPoint q.val = Ideal.span {z} :=
    (w.divisor_at b.manifold q.property).2.trans hz
  let l : through D q.val ↪ Fin (m+r) := a.slot
  refine ⟨⟨⟨ambient_dimension b.manifold w q a.dim,appendParameter s z,
    lift_maximal_ideal _ (M.ideal.germRestrict_surjective q) e s h,
    extendPosition _ l,extend_equations l s z v p⟩,?_⟩⟩
  apply lift_cut b.manifold w q V s hz
  rw [hs]
  exact a.cut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
