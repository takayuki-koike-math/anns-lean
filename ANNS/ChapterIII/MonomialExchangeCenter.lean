module

public import ANNS.ChapterIII.MonomialExchangePosition

/-! # ANNS III.2.71–72. A smooth incident center stays compatible upon adding a transverse hypersurface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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


open Dimension Along
variable {α : Type} {z : O} {l : α ↪ Fin d} {s : Fin d → O}

theorem CenterBasis.add_hypersurface (b : Boundary (augmented W D))
    (a : CenterBasis D Z x m r) (hx : x ∈ Z) (hw : Z ⊆ W) :
    Nonempty (CenterBasis (augmented W D) Z x m r) := by
  obtain ⟨u,I,hu,hI,t⟩ := b.independent_equation (hw hx)
  let l := normalSlots m r
  have v : u ∈ Ideal.span (range (a.param ∘ l)) := by
    have e : (vanishing R W).atPoint x ≤ (vanishing R Z).atPoint x :=
      vanishing_le (Eventually.of_forall fun _ h => hw h)
    rw [hu,a.cut,Ideal.span_singleton_le_iff_mem] at e
    exact e
  have y (j : Fin r) : (a.param ∘ l) j ∈ maximalIdeal (LocalRing R x) :=
    a.gen.ge (Ideal.subset_span (mem_range_self (l j)))
  obtain ⟨j,hj,solve⟩ := normal_generator _ y v t
  have free (k : through D x) : a.slot k ≠ l j := by
    intro e
    apply hj
    have z := hI k
    rw [a.equation,e,Ideal.span_singleton_le_iff_mem] at z
    exact z
  obtain ⟨g,c⟩ := exchange_block a.param l v j solve
  exact ⟨⟨⟨a.dim,Function.update a.param (l j) u,a.gen.trans g,fillPosition W a.slot (l j) free,
    fill_equations a.slot a.param u _ free hu a.equation⟩,a.cut.trans c⟩⟩

theorem Boundary.add_hypersurface [Finite ι] (b : Boundary (augmented W D))
    (hz : AnalyticSubset R Z) (hw : Z ⊆ W) (v : CompatibleCenter D Z) :
    CompatibleCenter (augmented W D) Z := by
  apply (compatible_iff_basis b hz).mpr
  intro x hx
  obtain ⟨m,n,⟨a⟩⟩ := (compatible_iff_basis b.forget hz).mp v x hx
  exact ⟨m,n,a.add_hypersurface b hx hw⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
