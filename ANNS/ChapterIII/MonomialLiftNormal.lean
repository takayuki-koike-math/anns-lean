module

public import ANNS.ChapterIII.MonomialLiftLabels

/-! # ANNS III.2.71–72. The ideal of a center in the ambient space from its normal parameters on the hypersurface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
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

theorem lift_cut (g : IsComplexManifold R) (w : SimpleEquation M)
    (q : M.ideal.base) (V : Set M.ideal.object.space)
    (s : Fin (m+r) → LocalRing R q.val) {z : LocalRing R q.val}
    (hz : M.atPoint q.val = Ideal.span {z})
    (a : (vanishing M.ideal.object V).atPoint q =
      Ideal.span (range ((M.ideal.germRestrict q ∘ s) ∘ (Fin.natAdd m : Fin r → Fin (m+r))))) :
    (vanishing R (M.ideal.inclusionMap.val.base '' V)).atPoint q.val =
      Ideal.span (range (appendParameter s z ∘ (Fin.natAdd m : Fin (r+1) → Fin (m+(r+1))))) := by
  have e : RingHom.ker (M.ideal.germRestrict q) = Ideal.span {z} :=
    (M.ideal.germRestrict_ker q).trans hz
  rw [span_tail]
  apply recover_ideal _ (M.ideal.germRestrict_surjective q) e
  · rw [M.ideal.germRestrict_ker]
    apply le_trans (w.divisor_at g q.property).2.ge
    exact vanishing_le (Eventually.of_forall fun _ e => inside_ambient M V e)
  rw [closed_image_equation]
  exact a

theorem ambient_dimension (g : IsComplexManifold R) (w : SimpleEquation M)
    (q : M.ideal.base) (a : ModeledAt M.ideal.object q d) :
    ModeledAt R q.val (d+1) := by
  obtain ⟨k,b⟩ := (w.divisor_at g q.property).1
  have e := (w.dim g q b.1).unique a
  exact e ▸ b.1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
