module

public import ANNS.ChapterIII.MarkedLine

/-! # ANNS III.2.71–72. Gluing the quotient and cancelling a Cartier factor on stalks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

variable {P Q : System R} {s : ι → Sections R.space U} {t : σ → Sections R.space U}

theorem Described.quotients (a : Described P U s) {f : Sections R.space U}
    (hf : Regular R f) (he : ∀ y : U, Q y.val = Ideal.span {germAt R y.property f})
    (h : ∀ x, P x ≤ Q x) :
    ∃ v : ι → Sections R.space U, (∀ i, s i = f * v i) ∧
      Described (fun x => divide (P x) (Q x)) U v := by
  have g (i : ι) : ∃ b, s i = f * b := by
    apply ExistsUnique.exists
    apply hf.quotient
    intro y
    apply Ideal.mem_span_singleton.mp
    rw [← he y]
    apply h
    rw [a _ y.property]
    exact Ideal.subset_span (mem_range_self i)
  choose v hv using g
  refine ⟨v,hv,?_⟩
  intro x hx
  dsimp only
  rw [a x hx,he ⟨x,hx⟩]
  simp only [hv,map_mul]
  exact divide_generators (hf ⟨x,hx⟩) (fun i => germAt R hx (v i))

theorem Local.quotient (a : Local P) (b : Line Q) (h : ∀ x, P x ≤ Q x) :
    Local fun x => divide (P x) (Q x) := by
  intro x
  obtain ⟨V,hv,n,s,hs⟩ := a x
  obtain ⟨W,hw,f,hf,he⟩ := b x
  let U := V ⊓ W
  let i : U ≤ V := inf_le_left
  let j : U ≤ W := inf_le_right
  have e (y : U) : Q y.val =
      Ideal.span {germAt R y.property (LocalEquation.cut j f)} := by
    rw [germ_cut]
    exact he ⟨_,j y.property⟩
  obtain ⟨v,_,h'⟩ := (hs.cut i).quotients (hf.cut_section j) e h
  exact ⟨U,⟨hv,hw⟩,n,v,h'⟩

theorem Line.unique (b : Line Q) (a : ∀ x, P x = Q x * I.atPoint x) :
    conditions (fun x => divide (P x) (Q x)) = I := by
  have he (x : R.space) : divide (P x) (Q x) = I.atPoint x := by
    obtain ⟨s,hs,e⟩ := b.generator x
    rw [a x]
    exact divide_cancel hs e _
  exact (congrArg (conditions (R := R)) (funext he)).trans (realization I)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
