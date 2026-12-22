module

public import ANNS.ChapterIII.AnalyticLevelCodimension

/-! # ANNS III.2.103. Hypersurfaces in nowhere dense analytic sets are precisely their codimension-one components -/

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

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

open Components

theorem constant_ambient (a : h.chart.atlas.Pure n) (x : R.space) :
    ambient R x = n := by
  rw [ambient,local_modeled h.chart,natDim_nat]
  exact a x

theorem constant_codim (a : h.chart.atlas.Pure n) (ha : AnalyticSubset R A)
    (hi : Irreducible R A) (hx : x ∈ A) (hx' : atPoint R A x = k) :
    PureCodim R A k := by
  intro y hy
  rw [← hx',atPoint,atPoint,constant_ambient (h := h) a,constant_ambient (h := h) a,
    Codimension.inside,Codimension.inside,hi.constant (example_2_31_i h) ha hy hx]

theorem contained_prime (a : h.chart.atlas.Pure n) (hb : AnalyticSubset R B)
    (hi : Irreducible R B) (he : interior B = ∅) (hs : P.val ⊆ B) : P.val = B := by
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  have hm := codim_mono (example_2_31_i h) P.property.1 hb hs hx
  have hc : atPoint R B x = 1 :=
    le_antisymm (hm.trans_eq (P.property.2.2 x hx)) (codim_pos h hb he (hs hx))
  let Q : Component R := ⟨B,hb,hi,constant_codim (h := h) a hb hi (hs hx) hc⟩
  exact congrArg Subtype.val (Principal.prime_eq h (P := P) (Q := Q) hs)

theorem component_iff (a : h.chart.atlas.Pure n) (he : interior A = ∅) :
    P.val ∈ components R A ↔ P.val ⊆ A := by
  refine ⟨fun hm ↦ hm.1.2.2,fun hs ↦ ⟨⟨P.property.1,P.property.2.1,hs⟩,?_⟩⟩
  intro B hb hl
  have he' : interior B = ∅ := eq_empty_of_subset_empty ((interior_mono hb.2.2).trans he.le)
  exact (contained_prime (h := h) (P := P) a hb.1 hb.2.1 he' hl).ge

theorem prime_finite (a : h.chart.atlas.Pure n) (ha : AnalyticSubset R A)
    (he : interior A = ∅) :
    LocallyFinite fun i : {P : Component R // P.val ⊆ A} ↦ i.val.val := by
  let f : {P : Component R // P.val ⊆ A} → components R A :=
    fun i ↦ ⟨i.val.val,(component_iff (h := h) a he).mpr i.property⟩
  have hi : Function.Injective f := fun i j hij ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : components R A ↦ z.val) hij))
  exact (locally_finite (example_2_31_i h) ha).comp_injective hi

theorem prime_countable (a : h.chart.atlas.Pure n) (ha : AnalyticSubset R A)
    (he : interior A = ∅) :
    {P : Component R | P.val ⊆ A}.Countable := by
  let _ := h.countable
  let _ := h.hausdorff
  let _ := remark_2_30 (example_2_31_i h)
  exact countable_coe_iff.mp (countable_univ_iff.mp
    ((prime_finite (h := h) a ha he).countable_univ fun i ↦ Weil.Component.nonempty i.val))

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
