module

public import ANNS.ChapterIII.MonomialLiftBasis

/-! # ANNS III.2.71–72. An adapted center on one label is adapted in the ambient manifold. -/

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

theorem Boundary.lift_center [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (v : AnalyticSubset M.ideal.object V)
    (c : CompatibleCenter (inverse M.ideal.inclusionMap D) V) :
    CompatibleCenter (augmented M.ideal.support D) (M.ideal.inclusionMap.val.base '' V) := by
  have a := IdealComparison.image_analytic M.ideal V M.finite v
  apply (compatible_iff_basis b a).mpr
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨m,n,⟨u⟩⟩ := (compatible_iff_basis (b.on_slice w) v).mp c q hq
  exact ⟨m,n+1,u.ambient b w q⟩

theorem Boundary.lift_respects [Fintype ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (v : AnalyticSubset M.ideal.object V)
    (c : Respects M.ideal.object (M.ideal.inclusionMap.val.base ⁻¹' selected D Finset.univ) V) :
    Respects R (M.ideal.support ∪ selected D Finset.univ) (M.ideal.inclusionMap.val.base '' V) := by
  rw [← selected_augmented]
  apply b.respects
  apply b.lift_center w v
  exact c (b.on_slice w) (selected_inverse _ _ _).le

theorem Boundary.lift_after [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (v : AnalyticSubset M.ideal.object V)
    (c : CompatibleCenter (inverse M.ideal.inclusionMap D) V)
    (a : Stage π (M.ideal.inclusionMap.val.base '' V)) :
    Boundary (after π (augmented M.ideal.support D) (M.ideal.inclusionMap.val.base '' V)) :=
  b.adapted (b.lift_center w v c) a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
