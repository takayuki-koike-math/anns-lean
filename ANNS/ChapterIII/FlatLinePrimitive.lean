module

public import ANNS.ChapterIII.FlatPrimitiveCoordinates
public import ANNS.ChapterIII.FlatFrameHessian
public import ANNS.ChapterIII.PluriharmonicSmooth

/-! # ANNS V.4.7. A pluriharmonic primitive of a unitary flat line bundle cocycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open scoped Bundle ContDiff Manifold Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n p q : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)]
variable {P : Presentation A V 1}
open Atlas Set
open scoped Matrix
variable {x : X} {i j : P.I} {f : X → ℂ}

def Primitive (A : Atlas X) (U : J → Opens X) (ρ a : J → J → X → ℂ) (h : J → X → ℂ) : Prop :=
  (∀ i, A.PluriharmonicOn (h i) (U i)) ∧
  ∀ i j x, x ∈ U i → x ∈ U j → ρ i j x * h j x - h i x = a i j x

variable {a ρ : J → J → X → ℂ} {h : J → X → ℂ}

theorem Primitive.split_near (v : Primitive A U ρ a h) (i : J) (hx : x ∈ U i) :
    ∃ W, x ∈ W ∧ IsOpen W ∧ _root_.IsConnected W ∧ W ⊆ U i ∧ A.SplitOn (h i) W :=
  (v.1 i).split_near (U i).isOpen hx

theorem Primitive.smooth (v : Primitive A U ρ a h) (b : A.Pure n) (i : J) (hx : x ∈ U i) :
    letI := b.charted
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ (h i) x :=
  b.pluri_smooth (v.1 i) (U i).isOpen hx

/-- In the chosen flat frames, the coordinate of a section on overlap ij
is expressed in frame i. The cover need not be finite, good or connected. -/
theorem lemma_4_7 [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (u : P.IsUnitaryFlat)
    (cover : iSup U = ⊤) {l : J → P.I} (hl : ∀ i, U i ≤ P.U (l i))
    (ha : Holomorphic (A := A) U a)
    (hc : Cocycle U (fun i j => factor P (l i) (l j)) a) :
    ∃ h, Primitive A U (fun i j => factor P (l i) (l j)) a h := by
  obtain ⟨t,ht,hd⟩ := section_primitive g u hg cover (fromFrame_closed hl ha hc)
  let h := fun i x => P.read (l i) x (Presentation.extend (t i).val x) 0
  have he (i : J) (y : X) (hy : y ∈ U i) :
      h i y = P.read (l i) y ((t i).val ⟨y,hy⟩) 0 :=
    congrArg (fun v => P.read (l i) y v 0) (Presentation.extend_eq (t i).val ⟨y,hy⟩)
  refine ⟨h,fun i => (hd i).pluriharmonic (P.smoothEquiv_eval (t i)) (hl i) 0 (he i),?_⟩
  intro i j y hi hj
  rw [he j y hj,he i y hi,← change_read (hl i hi) (hl j hj),← Pi.sub_apply,← map_sub,
    ht i j y hi hj,fromFrame_read hl ha i j hi hj]

end ANNS.ChapterIII.FlatPrimitive
