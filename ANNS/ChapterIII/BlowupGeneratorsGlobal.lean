module

public import ANNS.ChapterIII.BlowupGeneratorsPoint

/-! # ANNS III.2.71–72. A finite generating tuple gives a blow-up via the origin in affine space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open Coordinates ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

def Generated (I : DefiningIdeal R) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Sections R.space ⊤), ∀ x : R.space,
    I.atPoint x = Ideal.span (range fun i => globalGerm R x (s i))

theorem pad (s : Fin n → Sections R.space ⊤) (x : R.space) :
    Ideal.span (range fun i => globalGerm R x ((Fin.cons 0 s : Fin (n+1) → Sections R.space ⊤) i)) =
      Ideal.span (range fun i => globalGerm R x (s i)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ]
      exact Ideal.subset_span ⟨j,rfl⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Ideal.subset_span ⟨i.succ,by simp only [Fin.cons_succ]⟩

theorem Generated.affine (hi : Generated I) (h : IsComplexSpace R) :
    ∃ (n : ℕ) (D : Opens (H (n+1))) (p : D) (f : R ⟶ model D),
      I = extendIdeal f (vanishing (model D) {p}) := by
  obtain ⟨n,s,hs⟩ := hi
  let D := (⊤ : Opens (H (n+1)))
  let p : D := ⟨0,trivial⟩
  let t : Fin (n+1) → Sections R.space ⊤ := Fin.cons 0 s
  obtain ⟨f,hf,_⟩ := Descent.exists_tuple (Δ := D) h t (fun _ => trivial)
  refine ⟨n,D,p,f,?_⟩
  have he (i : Fin (n+1)) : offset p i = coord D i := by
    rw [offset,show p.val i = 0 from rfl,map_zero,sub_zero]
  apply DefiningIdeal.ext_stalk
  intro x
  rw [hs,extend_generators]
  simp_rw [he,hf]
  exact (pad s x).symm

theorem Generated.admits (hi : Generated I) (h : IsComplexSpace R) (hr : Reduced R)
    (hd : Dense I.supportᶜ) : Admits I := by
  obtain ⟨n,D,p,f,rfl⟩ := hi.affine h
  obtain ⟨T,π,a,d⟩ := Coordinates.on_domain n D p
  have he : Admits (vanishing (model D) {p}) :=
    ⟨T,π,by rw [support_vanishing a.analytic]; exact a,d⟩
  rw [extend_support] at hd
  exact he.pull h hr f hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
