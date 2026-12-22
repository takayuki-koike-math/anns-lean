module

public import ANNS.ChapterIII.MonomialSystemIdeal

/-! # ANNS III.2.71–72. Local generators and coherence from the stalk presentation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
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
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

variable {i₀ : ι} {u : ι → ℕ} {w : σ → ι → ℕ}

variable [Fintype ι]

variable {K : Set R.space}

theorem Equations.generators (a : Equations D U) (w : σ → ι → ℕ)
    (e : Fin n ≃ σ) (p : R.space) (hp : p ∈ U) :
    (⨆ t, term D p (w t)) =
      generatedAt (R := R) (fun j => a.product (w (e j))) hp := by
  refine le_antisymm (iSup_le fun t => ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨j,rfl⟩ := e.surjective t
    rw [a.germ _ ⟨p,hp⟩]
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.subset_span (Set.mem_range_self j))
  rintro _ ⟨j,rfl⟩
  apply (le_iSup (fun t => term D p (w t)) (e j))
  rw [a.germ _ ⟨p,hp⟩]
  exact Ideal.subset_span (mem_singleton _)

theorem Presented.finite [Finite σ] (t : Presented I D w) (h : Boundary D) :
    LocallyFinitelyGenerated I.asModule := by
  let _ := Fintype.ofFinite σ
  let e := (Fintype.equivFin σ).symm
  apply I.finite_iff.mpr
  intro p
  obtain ⟨U,hp,⟨a⟩⟩ := h.equations p
  exact ⟨U,hp,Fintype.card σ,fun j => a.product (w (e j)),
    fun y hy => (t y).trans (a.generators w e y hy)⟩

theorem Presented.coherent [Finite σ] (t : Presented I D w) (h : Boundary D) :
    I.IsCoherent := h.space.coherent.sub I.sub.ι (t.finite h)

theorem Boundary.coherent [Finite σ] (h : Boundary D) (w : σ → ι → ℕ) :
    (ideal D w).IsCoherent := (h.presentation w).coherent h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
