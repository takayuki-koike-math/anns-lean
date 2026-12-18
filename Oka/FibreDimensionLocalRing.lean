module

public import Oka.FibreDimensionPositive
public import Oka.AnalyticDimensionHyperplane

/-! Krull dimension of a possibly nonreduced closed subspace computed in the full ambient local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open AnalyticDimension Normalize

theorem quotient_onto {R S : Type} [CommRing R] [CommRing S] (u : R →+* S)
    (h : Function.Surjective u) (B : Ideal S) :
    Nonempty ((R ⧸ B.comap u) ≃+* S ⧸ B) := by
  let v := (Ideal.Quotient.mk B).comp u
  have e : B.comap u = RingHom.ker v := by
    ext x
    change u x ∈ B ↔ Ideal.Quotient.mk B (u x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  exact ⟨(Ideal.quotEquivOfEq e).trans
    (RingHom.quotientKerEquivOfSurjective (f := v) (Ideal.Quotient.mk_surjective.comp h))⟩

theorem comap_vanishing (E : Set X) (x : X) :
    (vanishing X.A E x).comap (StalkRing.reduce X.T x) = Components.along X.T E x := by
  rw [vanishing_along]
  ext s
  obtain ⟨U,_,hx,t,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens X) from trivial)
  rw [Ideal.mem_comap,reduce_germ,Components.along_iff,Components.along_iff]
  rfl

theorem closed_dimension (P : ClosedIdeal X) (x : X) :
    localDim X.A P.locus x = ringKrullDim (X.LocalRing x ⧸ P.ideal x) := by
  obtain ⟨t⟩ := quotient_onto (StalkRing.reduce X.T x) (reduce_onto X.T x)
    (vanishing X.A P.locus x)
  refine (ringKrullDim_eq_of_ringEquiv t.symm).trans ?_
  rw [comap_vanishing,ClosedIdeal.locus,← P.finite.radical_eq X.T X.atlas]
  exact quotient_radical (P.ideal x)

theorem dimension_eq (f : X ⟶ Y) (x : X) :
    dimension f x = ringKrullDim
      (X.LocalRing x ⧸ (maximal Y.T (f.base x)).map (f.stalkMap x)) := by
  have h := closed_dimension (closedFibre f (f.base x)) x
  rw [fibre_locus,fibre_ideal] at h
  exact h
end Oka.Grauert.AnalyticSpace.FibreDimension
