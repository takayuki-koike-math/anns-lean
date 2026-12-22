module

public import ANNS.ChapterIII.SeparationSection

/-! # ANNS III.2.71–72. Factorization into the coordinate slice on reduced sources -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

variable (O : Opens (H (m+r)))

theorem project_slice (h : IsComplexSpace S) (hr : Reduced S) (f : S ⟶ model O)
    (hf : ∀ p, Slice.last m r (show O from f.val.base p).val = 0) :
    ∃ g : S ⟶ model (cut O), g ≫ insertZero O = f := by
  let s := fun i : Fin m => pull f (coord O (i.castAdd r))
  have he (p : S.space) : tuple (R := S) s p =
      Slice.first m r (show O from f.val.base p).val :=
    funext fun i => (base_coord f p (i.castAdd r)).symm
  have hs (p : S.space) : tuple (R := S) s p ∈ cut O := by
    change Slice.incl m r _ ∈ O
    rw [he,Slice.incl_first (hf p)]
    exact (show O from f.val.base p).property
  obtain ⟨g,hg,_⟩ := Descent.exists_tuple h s hs
  refine ⟨g,reduced_model_ext h hr fun p => ?_⟩
  have hb : (show cut O from g.val.base p).val = tuple (R := S) s p := by
    funext i
    rw [base_coord,hg]
    rfl
  apply Subtype.ext
  exact (insert_base O (g.val.base p)).trans
    ((congrArg (Slice.incl m r) (hb.trans (he p))).trans (Slice.incl_first (hf p)))

theorem slice_unique (h : IsComplexSpace S) (hr : Reduced S)
    {f g : S ⟶ model (cut O)} (e : f ≫ insertZero O = g ≫ insertZero O) : f = g :=
  reduced_model_ext h hr fun p => insert_injective O (map_comp _ _ e p)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
