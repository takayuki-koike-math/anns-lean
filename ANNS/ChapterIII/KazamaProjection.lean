module

public import ANNS.ChapterIII.KazamaBaseCurve

/-! # ANNS III.2.198. The base quotient and the projection of a suspension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 945000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}

theorem q_map_open (h : IsOpen D) (i : D ⊆ (starPlane : Set ℂ)) :
    IsOpenMap (D.domRestrict (q A)) := by
  intro T o
  have e : D.domRestrict (q A) '' T = q A '' (Subtype.val '' T) := by
    rw [image_image]
    rfl
  rw [e]
  exact q_open A (h.isOpenMap_subtypeVal T o)
    (by rintro _ ⟨x,_,rfl⟩;exact i x.property)

theorem q_openQuotient :
    IsOpenQuotientMap ((starPlane : Set ℂ).domRestrict (q A)) := by
  refine ⟨?_,continuousOn_iff_continuous_domRestrict.mp (q_cont A),
    q_map_open A starPlane.isOpen (Subset.refl _)⟩
  intro v
  obtain ⟨z,i,_,h⟩ := q_repr A v
  exact ⟨⟨z,star_mem.mpr (norm_pos_iff.mp (A.hpos.trans_le i))⟩,h⟩

variable (hu : ‖u‖ = 1)

def projection (v : Total A hu) : Curve A := q A ((representative A hu v).choose).1

theorem projection_apply (hx : x ∈ upstairs) :
    projection A hu (π A hu x) = q A x.1 := by
  let y := (representative A hu (π A hu x)).choose
  have j := (representative A hu (π A hu x)).choose_spec
  have k : y ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le j.1)
  obtain ⟨n,e⟩ := (π_fibres A hu hx k).mp j.2.2.symm
  exact ((q_fibres A (z:=x.1) (w:=y.1) hx k).mpr ⟨n,congrArg Prod.fst e⟩).symm

theorem projection_cont : Continuous (projection A hu) := by
  apply (project_quotient A hu).continuous_iff.mpr
  have m : Continuous (fun x : upstairs => q A x.val.1) :=
    (q_cont A).comp_continuous (continuous_subtypeVal.fst) (fun x => star_mem.mpr x.property)
  exact m.congr fun x => ((congrArg (projection A hu) (π_eq A hu x.property).symm).trans
    (projection_apply A hu x.property)).symm

theorem projection_open : IsOpenMap (projection A hu) := by
  intro S h
  let P := upstairs ∩ π A hu ⁻¹' S
  have o : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (open_upstairs.mem_nhds hx.1)
      (((π_cont A hu).continuousAt (open_upstairs.mem_nhds hx.1)).preimage_mem_nhds
        (h.mem_nhds hx.2))
  have e : projection A hu '' S = q A '' (Prod.fst '' P) := by
    ext v
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨x,i,_,rfl⟩ := representative A hu p
      have m : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
      exact ⟨x.1,⟨x,⟨m,hp⟩,rfl⟩,(projection_apply A hu m).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,hx.2,projection_apply A hu hx.1⟩
  rw [e]
  exact q_open A (isOpenMap_fst P o) (by rintro _ ⟨x,hx,rfl⟩;exact star_mem.mpr hx.1)

theorem projection_onto : Surjective (projection A hu) := by
  intro v
  obtain ⟨z,i,_,rfl⟩ := q_repr A v
  exact ⟨_,projection_apply A hu (x:=(z,0)) (norm_pos_iff.mp (A.hpos.trans_le i))⟩

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
