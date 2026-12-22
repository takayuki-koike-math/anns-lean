module

public import ANNS.ChapterIII.SeparationTrace

/-! # ANNS III.2.71–72. The last transform of the marked set is a labelled SNC hypersurface -/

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

def remaining (A : Finset ι) : {i // i ∉ A} ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩

def residual (D : ι → Set R.space) (A : Finset ι) :
    {i // i ∉ A} → Set (unionSpace D A).space :=
  traceLabels (embed D A) D (remaining A)

theorem residual_boundary (h : Boundary D) (hn : seam D A = ∅) :
    Boundary (residual D A) :=
  trace_union h (complex h A) (red h A) (defining D A).presentation
    (embed_range h A) (fun j => j.property) hn

theorem residual_eq [Fintype ι] (hn : seam D A = ∅) :
    marked D A = selected (residual D A) Finset.univ := by
  ext p
  constructor
  · rintro (hp | ⟨i,hi,hp⟩)
    · rw [hn] at hp
      exact False.elim hp
    exact ⟨⟨i,hi⟩,Finset.mem_univ _,hp⟩
  rintro ⟨⟨i,hi⟩,_,hp⟩
  exact Or.inr ⟨i,hi,hp⟩

def Labelled (T : LocRingSpC) (W : Set T.space) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (F : σ → Set T.space),
    Boundary F ∧ W = selected F Finset.univ

theorem Labelled.simple (h : Labelled R W) : Simple R W := by
  obtain ⟨σ,t,F,b,rfl⟩ := h
  exact b.simple _

theorem final_labels [Fintype ι] (h : Boundary D) (hn : seam D A = ∅) :
    Labelled (unionSpace D A) (marked D A) :=
  ⟨_,inferInstance,residual D A,residual_boundary h hn,residual_eq hn⟩

theorem final_simple [Fintype ι] (h : Boundary D) (hn : seam D A = ∅) :
    Simple (unionSpace D A) (marked D A) := (final_labels h hn).simple

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
