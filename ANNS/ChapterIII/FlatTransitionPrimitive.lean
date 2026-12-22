module

public import ANNS.ChapterIII.FlatGluedFrames
public import ANNS.ChapterIII.FlatLinePrimitive

/-! # ANNS V.4.7. Scalar formulation for the induction in V.4.8 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2930000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle ComplexTangent
open Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {ρ τ : J → J → X → ℂ}

/-- A usable form of V.4.7 for every flat transition system. The bundle and its
flat metric are produced from the scalar data. -/
theorem lemma_4_7_scalar [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler)
    (cover : iSup U = ⊤) (h : Flat U ρ) {a : J → J → X → ℂ}
    (ha : Holomorphic (A := A) U a) (hc : Cocycle U ρ a) :
    ∃ s, Primitive A U ρ a s := by
  let L := h.line A cover
  have he (i j : J) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      factor L i j x = ρ i j x := by
    unfold factor L
    rw [h.transition A cover i j hi hj]
  have hv : Cocycle U (fun i j => factor L i j) a := by
    intro i j k x hi hj hk
    change factor L i j x * a j k x - a i k x + a i j x = 0
    rw [he i j x hi hj]
    exact hc i j k x hi hj hk
  obtain ⟨s,hs,hd⟩ := lemma_4_7 g hg (h.unitary A cover) cover
    (l := fun i => i) (fun _ => le_rfl) ha hv
  refine ⟨s,hs,?_⟩
  intro i j x hi hj
  rw [← he i j x hi hj]
  exact hd i j x hi hj

end ANNS.ChapterIII.FlatPrimitive
