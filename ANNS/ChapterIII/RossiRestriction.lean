module

public import ANNS.ChapterIII.ContractionHull
public import ANNS.ChapterIII.RossiDerived

/-! # ANNS III.2.188. Rossi's map on a prescribed neighbourhood of the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
variable (h : IsComplexSpace R) {f : R ⟶ T} (p : IsReduction f)
variable {E : Set T.space} (b : ∀ y ∉ E, (f.val.base ⁻¹' {y}).Finite)
variable {V : Opens R.space} (v : f.val.base ⁻¹' E ⊆ (V : Set R.space))
variable {M : SheafOfModules.{0} (structureSheaf (R.restrict V))} {q : ℕ}

include h p b v in
theorem saturated :
    ∃ U : Opens T.space, ∀ x, x ∈ V ↔ f.val.base x ∈ U := by
  let := h.hausdorff
  refine ⟨⟨(f.val.base '' (V : Set R.space)ᶜ)ᶜ,
    (p.proper.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩,fun x => ⟨?_,?_⟩⟩
  · rintro hx ⟨y,hy,e⟩
    have a : f.val.base y ∉ E := fun t => hy (v t)
    have u := Oka.Grauert.Leray.finite_single (X := R.space) (Y := T.space) (f := f.val.base)
      (p.connected h (f.val.base y)) (b _ a) x y e.symm rfl
    exact hy (u ▸ hx)
  · intro t
    exact Classical.byContradiction fun u => t ⟨x,u,rfl⟩

include p b v in
theorem rossi_open (e : E.Finite) (d : HolomorphicallyConvex (R.restrict V))
    (m : Coherent M) (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (Rossi.restriction (open_complex h V) (Subtype.val ⁻¹' (f.val.base ⁻¹' E)) M μ q) := by
  obtain ⟨U,c⟩ := saturated h p b v
  let g := restrictTo h p.complex f V U c
  have t := open_reduction h p.complex f V U c p d
  let D : Set U := Subtype.val ⁻¹' E
  have l : D.Finite := e.preimage Subtype.val_injective.injOn
  have w (y : U) (hy : y ∉ D) : (g.val.base ⁻¹' {y}).Finite :=
    restricted_finite h p.complex f V U c (y := y) (b y.val hy)
  have j : Subtype.val ⁻¹' (f.val.base ⁻¹' E) = g.val.base ⁻¹' D := by
    ext x
    change f.val.base x.val ∈ E ↔ (g.val.base x).val ∈ E
    rw [show (g.val.base x).val = f.val.base x.val from restrictTo_apply h p.complex f V U c x]
  rw [j]
  exact Rossi.injective (open_complex h V) t.complex t.stein g t.proper l w m hq

include p b v in
theorem rossi_of_first (r : Reduced R) (e : E.Finite) (d : FiniteDegree (R.restrict V) 1)
    (m : Coherent M) (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (Rossi.restriction (open_complex h V) (Subtype.val ⁻¹' (f.val.base ⁻¹' E)) M μ q) := by
  have : LocallyRingedSpace.IsOpenImmersion (LocRingSpC.inclusion R V).val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  have l := ReducedFunctions.reduced_open (LocRingSpC.inclusion R V) r
  exact rossi_open h p b v e (convex (open_complex h V) l d) m hq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

