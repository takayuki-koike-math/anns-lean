module

public import ANNS.ChapterIII.IrreducibleSpace

/-! # ANNS III.2.40. A point is analytic, with the maximal ideal as its full vanishing ideal -/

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

namespace Dimension

open Branches
open scoped ENat

theorem singleton_model (D : Opens (H n)) (p : D) :
    AnalyticSubset (model D) {p} := by
  let s : Fin n → Sections (model D).space ⊤ :=
    fun i ↦ (show Sections (model D).space ⊤ from coord D i) - (model D).scalar (p.val i)
  have e : ZeroSet (R := model D) s = {p} := by
    ext y
    rw [in_zeros]
    have ht (i : Fin n) : atPointValue (model D) y (s i) = 0 ↔ y.val i = p.val i := by
      rw [show s i = (show Sections (model D).space ⊤ from coord D i) -
        (model D).scalar (p.val i) from rfl,map_sub,sub_eq_zero]
      exact iff_of_eq (congrArg₂ (· = ·) (coord_value y i) (scalar_value (model D) y (p.val i)))
    simp only [ht,Set.mem_singleton_iff]
    exact ⟨fun h ↦ Subtype.ext (funext h),by rintro rfl i; rfl⟩
  exact e ▸ analytic_zeroSet s

theorem pre_point (f : R ⟶ T) (hf : Function.Injective f.val.base) (x : R.space)
    (h : AnalyticSubset T {f.val.base x}) : AnalyticSubset R {x} := by
  have he : f.val.base ⁻¹' ({f.val.base x} : Set T.space) = {x} := by
    ext
    exact hf.eq_iff
  rw [← he]
  exact analytic_preimage h f

open LocRingSpC

theorem singleton_germ (h : IsComplexSpace R) (x : R.space) :
    Analytic R x (setGerm R x {x}) := by
  let P := h.patch x
  have hc := pre_point P.ideal.inclusionMap P.ideal.inclusion_closed.injective P.center
    (singleton_model P.domain _)
  obtain ⟨U,hu,m,s,hs⟩ := hc P.center
  have e : x ∈ imageOpen P.i U := ⟨P.center,hu,P.atCenter⟩
  refine ⟨imageOpen P.i U,e,m,fun i ↦ LocRingSpC.extend P.i U (s i),setGerm_eq.mpr ?_⟩
  filter_upwards [(imageOpen P.i U).isOpen.mem_nhds e] with y hy
  obtain ⟨q,hq,rfl⟩ := hy
  refine Iff.trans (zeros_iff (R := R) (fun i ↦ LocRingSpC.extend P.i U (s i))
    (show P.i.val.base q ∈ imageOpen P.i U from ⟨q,hq,rfl⟩)) ?_
  refine Iff.trans (forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0)
    (LocRingSpC.value_extend P.i U (s i) ⟨q,hq⟩))) ?_
  rw [← hs ⟨q,hq⟩,Set.mem_singleton_iff,Set.mem_singleton_iff]
  exact P.immersion.base_open.injective.eq_iff.symm.trans
    (iff_of_eq (congrArg (P.i.val.base q = ·) P.atCenter))

theorem point_ideal (x : R.space) :
    germIdeal R x (setGerm R x {x}) = IsLocalRing.maximalIdeal (LocalRing R x) := by
  apply Ideal.ext
  intro a
  obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  rw [germIdeal_eq,vanishing_germ,← R.germValue_eq_zero]
  constructor
  · intro e
    exact e.self_of_nhds hv rfl
  intro e
  apply Eventually.of_forall
  rintro _ _ rfl
  exact e

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
