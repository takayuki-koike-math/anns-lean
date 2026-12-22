module

public import ANNS.ChapterIII.MonomialPullFinish

/-! # ANNS III.2.71–72. Realizing a predetermined finite schedule as a log resolution -/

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

theorem after_step {φ : S ⟶ T} (hf : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (d : Stage π Z) (hz : Z ⊆ I.support)
    (s : Steps φ (extendIdeal π I).support n) (t : LogResolution (extendIdeal π I) φ) :
    Steps (φ ≫ π) I.support (n+1) ∧ LogResolution I (φ ≫ π) := by
  rw [extend_support] at s
  have he : Steps (φ ≫ π) I.support (n+1) := by
    rw [Nat.add_comm n 1]
    exact (Steps.single d hz).comp s
  refine ⟨he,resolve_of_steps (analytic_support I hf) hd t.smooth he ⟨?_,?_⟩⟩
  · rw [extend_comp]
    exact t.principal.invertible
  have h := t.principal.normal
  rw [extend_support] at h
  exact h

theorem Schedule.execute [Nonempty σ] {E : Faces ι} (s : Schedule E w n) :
    ∀ [Fintype ι] {L : LocRingSpC} {J : DefiningIdeal L} {F : ι → Set L.space},
      faces F ⊆ E → Boundary F → Presented J F w → LocallyFinitelyGenerated J.asModule →
        ∃ (T : LocRingSpC) (π : T ⟶ L), Steps π J.support n ∧ LogResolution J π := by
  induction s with
  | finish hm =>
    intro _ L J F he h e hf
    obtain ⟨hi,hn⟩ := e.finish h hf (fun _ hs => hm _ (he hs))
    exact ⟨L,𝟙 L,Steps.identity h.space (Components.manifold_reduced h.manifold) _,
      identity_resolution h.manifold hi hn⟩
  | @step ι E w n C hc hw _ ih =>
    intro _ L J F he h e hf
    have hn : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨T,π,d,h',hr⟩ := h.next hn
    obtain ⟨S,φ,a,b⟩ := ih (hr.subset he) h' (e.up h hn d) (extend_finite π hf)
    exact ⟨S,φ ≫ π,after_step hf (e.dense h) d (e.contains h hw) a b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
