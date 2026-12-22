module

public import ANNS.ChapterIII.PanelTransforms

/-! # ANNS III.2.73. Strict transform in coordinates as the closure off the exceptional axis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Along
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable (a : Panel M) [T2Space X] [SecondCountableTopology X]

def Part (i : Fin 2) (S : Set (H 2)) : Prop :=
  IsClosed S ∧ ∀ z ∈ S, z ∈ closure {w : H 2 | w ∈ S ∧ w i ≠ 0}

theorem Part.closed {i : Fin 2} {S : Set (H 2)} (h : Part i S) :
    closure {w : H 2 | w ∈ S ∧ w i ≠ 0} = S :=
  Set.Subset.antisymm (closure_minimal (fun _ h ↦ h.1) h.1) (fun z ↦ h.2 z)

theorem Part.away {i : Fin 2} {S : Set (H 2)} (hc : IsClosed S)
    (h : ∀ z ∈ S, z i ≠ 0) : Part i S :=
  ⟨hc,fun z hz ↦ subset_closure ⟨hz,h z hz⟩⟩

theorem Part.param {i : Fin 2} {S : Set (H 2)} (hc : IsClosed S)
    (f : ℂ → H 2) (hf : Continuous f)
    (hs : ∀ t, t ≠ 0 → f t ∈ S ∧ f t i ≠ 0) (hr : S ⊆ range f) : Part i S := by
  refine ⟨hc,fun z hz ↦ ?_⟩
  obtain ⟨t,rfl⟩ := hr hz
  have e : f '' ({0} : Set ℂ)ᶜ ⊆ {w : H 2 | w ∈ S ∧ w i ≠ 0} := by
    rintro _ ⟨u,hu,rfl⟩
    exact hs u hu
  exact closure_mono e (mem_closure_image hf.continuousAt (dense_compl_singleton (0 : ℂ) t))

theorem trace (b : Panel a.up) (P : Weil.Component M.object)
    (z : H 2) {i : Fin 2} {S : Set (H 2)} (hs : Part i S)
    (he : ∀ w, a.center.proj (b.loc w) = a.origin ↔ w i = 0)
    (h : ∀ w, w i ≠ 0 → (a.center.proj (b.loc w) ∈ P.val ↔ w ∈ S)) :
    b.loc z ∈ (a.lift P).val ↔ z ∈ S := by
  let D := {q : a.center.space | a.center.proj q ∈ P.val ∧ a.center.proj q ≠ a.origin}
  have eq : b.loc ⁻¹' D = {w : H 2 | w ∈ S ∧ w i ≠ 0} := by
    ext w
    exact ⟨fun hq ↦ ⟨(h w (mt (he w).mpr hq.2)).mp hq.1,mt (he w).mpr hq.2⟩,
      fun hw ↦ ⟨(h w hw.2).mpr hw.1,mt (he w).mp hw.2⟩⟩
  change z ∈ b.loc ⁻¹' closure D ↔ _
  rw [b.embedding.isOpenMap.preimage_closure_eq_closure_preimage b.embedding.continuous,
    eq,hs.closed]

theorem first_trace (P : Weil.Component M.object) {S : Set (H 2)} (hs : Part 0 S)
    (h : ∀ w : H 2, w 0 ≠ 0 → (a.loc (fstMap w) ∈ P.val ↔ w ∈ S)) (z : H 2) :
    a.first.loc z ∈ (a.lift P).val ↔ z ∈ S :=
  a.trace a.first P z hs a.first_exc fun w hw ↦ by rw [a.first_map];exact h w hw

theorem second_trace (P : Weil.Component M.object) {S : Set (H 2)} (hs : Part 1 S)
    (h : ∀ w : H 2, w 1 ≠ 0 → (a.loc (sndMap w) ∈ P.val ↔ w ∈ S)) (z : H 2) :
    a.second.loc z ∈ (a.lift P).val ↔ z ∈ S :=
  a.trace a.second P z hs a.second_exc fun w hw ↦ by rw [a.second_map];exact h w hw

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
