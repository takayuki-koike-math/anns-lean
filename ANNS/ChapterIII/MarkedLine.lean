module

public import ANNS.ChapterIII.MarkedCancel

/-! # ANNS III.2.71–72. A locally regular principal factor, on possibly nonreduced spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

def Line (P : System R) : Prop :=
  ∀ x, ∃ U : Opens R.space, x ∈ U ∧ ∃ f : Sections R.space U,
    Regular R f ∧ ∀ y : U, P y.val = Ideal.span {germAt R y.property f}

theorem line_iff : Line I.atPoint ↔ Modules.Invertible I.asModule :=
  invertible_iff_local.symm

theorem Line.locality (h : Line P) : Local P := by
  intro x
  obtain ⟨U,hx,f,_,he⟩ := h x
  refine ⟨U,hx,1,fun _ => f,?_⟩
  intro y hy
  rw [he ⟨y,hy⟩]
  simp

theorem Line.invertible (h : Line P) : Modules.Invertible (conditions P).asModule := by
  rw [← line_iff,funext h.locality.stalk]
  exact h

theorem Line.generator (h : Line P) (x : R.space) :
    ∃ a ∈ nonZeroDivisors (LocalRing R x), P x = Ideal.span {a} := by
  obtain ⟨U,hx,f,hr,e⟩ := h x
  exact ⟨_,hr ⟨x,hx⟩,e ⟨x,hx⟩⟩

theorem Line.pow (h : Line P) (n : ℕ) : Line fun y => P y ^ n := by
  intro x
  obtain ⟨U,hx,f,hr,e⟩ := h x
  refine ⟨U,hx,f^n,?_,?_⟩
  · intro y
    rw [map_pow]
    exact pow_mem (hr y) _
  intro y
  dsimp only
  rw [e y,Ideal.span_singleton_pow,map_pow]

theorem Line.mul (h : Line P) (h' : Line Q) : Line fun y => P y * Q y := by
  intro x
  obtain ⟨V,hv,f,hr,e⟩ := h x
  obtain ⟨W,hw,g,hg,k⟩ := h' x
  let U := V ⊓ W
  let i : U ≤ V := inf_le_left
  let j : U ≤ W := inf_le_right
  refine ⟨U,⟨hv,hw⟩,LocalEquation.cut i f * LocalEquation.cut j g,?_,?_⟩
  · intro y
    rw [map_mul]
    exact mul_mem (hr.cut_section i y) (hg.cut_section j y)
  intro y
  dsimp only
  rw [e ⟨_,i y.property⟩,k ⟨_,j y.property⟩,Ideal.span_singleton_mul_span_singleton,
    map_mul,germ_cut,germ_cut]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
