module

public import ANNS.ChapterIII.MonomialNextSwap

/-! # ANNS III.2.71–72. The total marked boundary during contact descent. -/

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


variable {D' : σ → Set R.space}

theorem selected_surjective [Fintype ι] [Fintype σ] (D : ι → Set R.space)
    (f : σ → ι) (hf : Function.Surjective f) :
    selected (D ∘ f) Finset.univ = selected D Finset.univ := by
  ext x
  constructor
  · rintro ⟨j,_,v⟩
    exact ⟨f j,Finset.mem_univ _,v⟩
  rintro ⟨i,_,v⟩
  obtain ⟨j,rfl⟩ := hf i
  exact ⟨j,Finset.mem_univ _,v⟩

theorem Boundary.augmented_total [Fintype ι] (u : Boundary (augmented Z D))
    (π : T ⟶ R) (W : Set R.space) :
    Modification.strict π W Z ∪ selected (after π D W) Finset.univ =
      π.val.base ⁻¹' (Z ∪ selected D Finset.univ ∪ W) := by
  rw [← selected_augmented,augmented_after,
    selected_surjective _ exchange exchange_inv.surjective,u.selected_after,selected_augmented]

theorem Boundary.augmented_restrict [Fintype ι] (u : Boundary (augmented M.ideal.support D))
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Boundary (augmented (M.pull i).ideal.support (inverse i D)) := by
  rw [FiniteIdeal.support_pull,← inverse_augmented]
  exact u.restrict i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
