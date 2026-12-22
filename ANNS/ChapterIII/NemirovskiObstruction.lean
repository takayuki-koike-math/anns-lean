module

public import ANNS.ChapterIII.NemirovskiFlatTrace

/-! # ANNS III.2.191. On a compact collar of a Levi-flat level the Stein side cannot support a strictly plurisubharmonic function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2620000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5300
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold Bundle
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection OneOne Levi
open scoped ComplexOrder ComplexConjugate TensorProduct
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {r n : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r) {b : A.Pure 2} (g : Fundamental.Metric b)
variable {ψ : X → ℝ} {c : OpenPartialHomeomorph X (H n)} {z : H n}
variable {K : Set X} {a : ℝ}
open Hodge MeasureTheory HodgeVolume
variable (h : SmoothReal A ψ)
variable {e : OpenPartialHomeomorph X (H 2)} {w : H 2}
variable (he : A.Admits ⟨2,e⟩) (hw : w ∈ e.target)
open Plurisubharmonic.Strict

open Hypersurface Defining Plurisubharmonic

def FlatZero (A : Atlas X) (ψ : X → ℝ) : Prop :=
  ∀ x, ψ x = 0 → ∃ e : OpenPartialHomeomorph X (H 2), A.Admits ⟨2,e⟩ ∧
    x ∈ e.source ∧ ∃ M : Set (H 2), Defines M ⊤ (ψ ∘ e.symm) (e x) ∧ LeviFlat M

def InteriorTest (A : Atlas X) (ψ f : X → ℝ) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (H 2), A.Admits ⟨2,e⟩ ∧ x ∈ e.source ∧
    fderiv ℝ (ψ ∘ e.symm) (e x) ≠ 0 ∧ (matrix (ψ ∘ e.symm) (e x)).PosSemidef ∧
    ContDiffAt ℝ 2 (f ∘ e.symm) (e x) ∧ StrictAt (Plane.ofReal (f ∘ e.symm)) (e x)

variable [T2Space X] [SigmaCompactSpace X]
variable (d : FlatZero A ψ) (k : IsCompact (slab ψ a))
variable {f : X → ℝ} (p : ∀ x ∈ strip ψ a, InteriorTest A ψ f x)

include d k in
theorem collar_vanish (q : ∀ x ∈ strip ψ a, ∃ e : OpenPartialHomeomorph X (H 2),
    A.Admits ⟨2,e⟩ ∧ x ∈ e.source ∧ (matrix (ψ ∘ e.symm) (e x)).PosSemidef) :
    ∀ x ∈ strip ψ a, mass P g h x = 0 ∧ traceMass P g h x = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have z : DividesNear ψ (traceMass P g h) := by
    intro x hx
    obtain ⟨e,he,i,M,j,v⟩ := d x hx
    exact trace_division P g h he i j v
  have s : ∀ x ∈ strip ψ a, 0 ≤ mass P g h x ∧ 0 ≤ traceMass P g h x := by
    intro x hx
    obtain ⟨e,he,i,l⟩ := q x hx
    exact density_sign P g h he i l
  exact vanish h.continuous k (mass_continuous P g h) (trace_continuous P g h)
    (dV g) z (fun x hx => (s x hx).1) (fun x hx => (s x hx).2) (stokes_profile P g h k)

include P g h d k p in
theorem obstruction (ne : (strip ψ a).Nonempty) (c : ContinuousOn f (strip ψ a)) : False := by
  obtain ⟨y,hy,u,hu,L⟩ := contact h.continuous k ne.choose_spec c
  obtain ⟨e,he,i,v,b,hf,r⟩ := p y hy
  have m : IsLocalMax (fun z => (f ∘ e.symm) z - u ((ψ ∘ e.symm) z)) (e y) := by
    have j := (e.continuousAt_symm (e.map_source i)).tendsto
    rw [e.left_inv i] at j
    change ∀ᶠ z in 𝓝 (e y), f (e.symm z) - u (ψ (e.symm z)) ≤
      f (e.symm (e y)) - u (ψ (e.symm (e y)))
    rw [e.left_inv i]
    exact j.eventually L
  have w := positive_at_contact ((h he _ (e.map_source i)).of_le (by simp)) v b hf r
    (hu.contDiffAt.of_le (by simp)) m
  have z := collar_vanish P g h d k (by
    intro x hx
    obtain ⟨c,hc,m,_,l,_⟩ := p x hx
    exact ⟨c,hc,m,l⟩)
  exact w.ne' (trace_vanish P g h he i ((z y hy).2))

end ANNS.ChapterIII.Nemirovski
