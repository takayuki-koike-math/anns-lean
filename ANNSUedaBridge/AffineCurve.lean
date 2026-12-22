module

public import ANNSUedaBridge.AffineAverage

/-! # ANNS V.4.10. A smooth strict exhaustion at the critical growth on a curve. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Plurisubharmonic Plurisubharmonic.Strict Calculus
open scoped ComplexOrder
variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y} {f g : Y → ℝ}

structure StrictExhaustion (D : Bundle A B J) (f : Y → ℝ) : Prop
    extends Exhausts D f where
  global : B.RealCOn ∞ f univ
  strict : B.StrictPshOn (Plane.ofReal f) univ

/-- The correction is bounded on the whole space. Its coefficient, support
and order at infinity have all been chosen before selecting any fiber point. -/
theorem Gauge.curve [ConnectedSpace X] [CompactSpace X] [T2Space X] (p : Gauge D)
    (b : A.Pure 1) (hn : ¬ D.HasSection) :
    ∃ f : Y → ℝ, StrictExhaustion D f ∧
      ∃ C : ℝ, ∀ y, p.ψ y ≤ f y ∧ f y ≤ p.ψ y + C := by
  let S x := Classical.choice (p.frame b x)
  let T x := Classical.choice ((S x).window hn)
  choose U ho hu hU using fun x => (T x).active
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  have hh (x : X) : ∃ i : I, x ∈ U i.val := by
    obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp (hI (mem_univ x))
    exact ⟨⟨i,hi⟩,e⟩
  let x₀ : X := Classical.arbitrary _
  let : Nonempty (↥I) := ⟨(hh x₀).choose⟩
  let a (i : I) := (T i.val).piece
  have hs (y) : ∃ i, (read B (a i) y).PosDef := by
    obtain ⟨i,hi⟩ := hh (D.π y)
    exact ⟨i,hU _ _ hi⟩
  obtain ⟨f,hf,hp,C,hC⟩ := average (p := p) (a := a)
    (b := fun i => 1 + 2 * step (T i.val).M) (fun i => (T i.val).mild) hs
    (fun i => (T i.val).size)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y trivial).continuousAt
  have hk (r : ℝ) : IsCompact {y | f y ≤ r} :=
    (p.compact r).of_isClosed_subset (isClosed_le hc continuous_const)
      (fun y hy => (hC y).1.trans hy)
  exact ⟨f,⟨⟨hc,hp.psh,hk,⟨∅,isCompact_empty,by simpa using hf⟩,
    p.bound_preserves hC⟩,hf,hp⟩,C,hC⟩

end
end ANNS.ChapterV.Affine
