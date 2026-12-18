module

public import ANNS.Riemann.Slab
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Complex.Basic

/-! # The closure of each open band is an embedded closed disc

Use gauge rescaling in the plane of the polygon, then the explicit map
to the graph band. The homeomorphism identifies the two open interiors.
-/

@[expose] public section
noncomputable section
open Set Metric Topology

namespace ANNS.Riemann

/-- A parametrized open disc together with its entire closure. -/
def IsDiscDomain {X : Type*} [TopologicalSpace X] (V : Set X) : Prop :=
  IsOpen V ∧ interior (closure V) = V ∧
  ∃ e : closedBall (0 : ℂ) 1 ≃ₜ closure V,
    ∀ z, (e z).val ∈ V ↔ z.val ∈ ball (0 : ℂ) 1

namespace IsGraphBand
variable {a b : ℝ} {f g : ℝ → ℝ} (h : IsGraphBand a b f g)

include h in
theorem interior_band : interior (Band a b f g) = openBand a b f g := by
  refine Subset.antisymm ?_ (interior_maximal openBand_subset_band h.isOpen_openBand)
  intro p hp
  have hx : Continuous (fun t : ℝ => (t, p.2)) := by fun_prop
  have hy : Continuous (fun t : ℝ => (p.1, t)) := by fun_prop
  change p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (f p.1) (g p.1)
  rw [← interior_Icc, ← interior_Icc]
  constructor
  · apply interior_mono (s := (fun t => (t,p.2)) ⁻¹' Band a b f g) (fun _ he => he.1)
    exact preimage_interior_subset_interior_preimage hx hp
  · apply interior_mono (s := (fun t => (p.1,t)) ⁻¹' Band a b f g) (fun _ he => he.2)
    exact preimage_interior_subset_interior_preimage hy hp

theorem homeomorph_interior (p : Band.polygon a b f g) :
    (h.homeomorph p).val ∈ openBand a b f g ↔ p.val ∈ interior (Band.polygon a b f g) := by
  let x : Icc a b := ⟨p.val.1,p.property.1⟩
  have lower : (h.homeomorph p).val.2 = f p.val.1 ↔ p.val.2 = 0 := by
    constructor
    · intro e
      have ht : h.homeomorph p = h.bottom x := Subtype.ext (Prod.ext (h.homeomorph_fst p) e)
      exact congrArg (fun q : Band.polygon a b f g => q.val.2)
        (h.homeomorph.injective (ht.trans (h.homeomorph_bottom x).symm))
    · intro e
      have ht : p = h.model.bottom x := Subtype.ext (Prod.ext rfl e)
      exact congrArg (fun q : Band a b f g => q.val.2)
        ((congrArg h.homeomorph ht).trans (h.homeomorph_bottom x))
  have upper : (h.homeomorph p).val.2 = g p.val.1 ↔
      p.val.2 = Band.height a b f g p.val.1 := by
    constructor
    · intro e
      have ht : h.homeomorph p = h.top x := Subtype.ext (Prod.ext (h.homeomorph_fst p) e)
      exact congrArg (fun q : Band.polygon a b f g => q.val.2)
        (h.homeomorph.injective (ht.trans (h.homeomorph_top x).symm))
    · intro e
      have ht : p = h.model.top x := Subtype.ext (Prod.ext rfl e)
      exact congrArg (fun q : Band a b f g => q.val.2)
        ((congrArg h.homeomorph ht).trans (h.homeomorph_top x))
  have hq : (h.homeomorph p).val.2 ∈ Icc (f (h.homeomorph p).val.1) (g (h.homeomorph p).val.1) :=
    (h.homeomorph p).property.2
  have hp : p.val.2 ∈ Icc 0 (Band.height a b f g p.val.1) := p.property.2
  rw [h.homeomorph_fst] at hq
  rw [Band.mem_interior_polygon_iff]
  simp only [openBand, mem_ofPred, h.homeomorph_fst, mem_Ioo]
  simp only [mem_Icc] at hq hp
  grind

include h in
theorem disc_domain : IsDiscDomain (openBand a b f g) := by
  let L := Complex.equivRealProdCLM.symm
  let P := Band.polygon a b f g
  let T := L '' P
  have hp : IsCompact P := h.model.isCompact
  have ht : IsCompact T := hp.image L.continuous
  have hc : Convex ℝ T := (Band.convex_polygon a b f g).linear_image L.toLinearEquiv.toLinearMap
  have hi : (interior T).Nonempty := by
    change (interior (L.toHomeomorph '' P)).Nonempty
    rw [← Homeomorph.image_interior]
    exact Set.Nonempty.image _ ⟨_, Band.center_mem_interior h.lt f g⟩
  obtain ⟨e,_,hc',_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi ht.isBounded
  rw [ht.isClosed.closure_eq] at hc'
  let j := L.toHomeomorph.trans e
  have hj : j '' P = closedBall 0 1 := by
    change (e ∘ L.toHomeomorph) '' P = _
    rw [image_comp]
    exact hc'
  have hj' : j '' interior P = ball 0 1 := by
    rw [j.image_interior, hj, interior_closedBall' _ _]
  let r : P ≃ₜ closedBall (0 : ℂ) 1 := j.subtype (fun z => by
    rw [← hj, j.injective.mem_set_image])
  refine ⟨h.isOpen_openBand, by rw [h.closure_openBand, h.interior_band], ?_⟩
  rw [h.closure_openBand]
  refine ⟨r.symm.trans h.homeomorph, ?_⟩
  intro z
  obtain ⟨x,rfl⟩ := r.surjective z
  rw [Homeomorph.trans_apply, r.symm_apply_apply, h.homeomorph_interior]
  change x.val ∈ interior P ↔ j x.val ∈ ball 0 1
  rw [← hj', j.injective.mem_set_image]

end IsGraphBand
end ANNS.Riemann
