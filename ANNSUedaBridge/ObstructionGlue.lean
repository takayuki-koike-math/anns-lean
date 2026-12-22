module

public import ANNSUedaBridge.ObstructionCorrection

/-! # ANNS IV.6.8. The vanishing class gives a global frame lift on the next jet. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

open InfinitesimalLayer
variable {s : P.JetSection C n}

def JetSection.Lifts (s : P.JetSection C n) :=
  ∃ t : P.JetSection C (n+1), t.Generates ∧ t.cut (Nat.le_succ n) = s

namespace Presentation
variable {I K : Type} (L : Presentation s I) (M : Presentation s K)

theorem glue (h : ∀ i j (p : C) (hi : p ∈ L.domain i) (hj : p ∈ L.domain j)
    (k : J) (hk : p ∈ P.patches C k), (L.lift i).coord k p hk hi = (L.lift j).coord k p hk hj) :
    s.Lifts := by
  have hcov (p : C) : ∃ i,p ∈ L.domain i :=
    Opens.mem_iSup.mp (show p ∈ iSup L.domain by rw [L.total]; trivial)
  choose r hr using hcov
  let part (k : J) (p : P.patches C k) :=
    (L.lift (r p.val)).coord k p.val p.property (hr p.val)
  have reg (k : J) : (localPredicate (E := ℂ × ℂ) C (n+1)).pred (part k) := by
    apply TopCat.LocalPredicate.locality
    intro p
    let A := L.lift (r p.val)
    let D := P.patches C k ⊓ L.domain (r p.val)
    let a : S D (n+1) := A.coordSection k inf_le_left inf_le_right
    refine ⟨D,⟨p.property,hr p.val⟩,homOfLE inf_le_left,?_⟩
    have e : (fun q : D => part k ⟨q.val,q.property.1⟩) = a.val := by
      funext q
      exact h _ (r p.val) q.val (hr q.val) q.property.2 k q.property.1
    exact e.symm ▸ a.property
  have law : P.jetLaw C (n+1) (fun k => ⟨part k, reg k⟩) :=
    fun i j p hi hj => ((L.lift (r p)).coord_law i j p hi hj (hr p)).symm
  let t : P.JetSection C (n+1) := ⟨_,law⟩
  refine ⟨t,fun i => jet_unit _ (fun p => ?_),?_⟩
  · exact (((L.lift (r p.val)).coord_unit i p.val p.property (hr p.val)).map
      (pointValue C _ p.val)).ne_zero
  apply JetSection.ext
  intro i
  apply Subtype.ext
  funext p
  exact (L.lift (r p.val)).coord_lower i p.val p.property (hr p.val)

theorem lifts_of_zero (h : L.obs = 0) : s.Lifts := by
  obtain ⟨f,hf⟩ := L.cycle.zero_iff.mp h
  let L' : Presentation s I := ⟨L.domain,L.total,fun i => (L.lift i).adjust (f i)⟩
  exact L'.glue (fun i j p hi hj =>
    (L.lift i).adjust_agree (L.lift j) (f i) (f j) p hi hj (hf i j p hi hj))

end Presentation
end Line

end
end ANNS.ChapterIV.SmoothCurve
