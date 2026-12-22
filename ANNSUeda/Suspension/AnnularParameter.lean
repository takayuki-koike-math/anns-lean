module

public import ANNSUeda.Suspension.ThinSheet

/-! # ANNS IV.7. Annular parameterizations are injective and open on both windows. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {ε : ℝ} {ζ ξ : ℂ}

def annPoint (p : ℂ × ℂ) := S.point (S.sheet p.1,p.2)
def toAnn (p : ℂ × ℂ) := (cyl (p.1-S.τ),p.2)

theorem height_lift (z : ℂ) : (S.sheet (cyl (z-S.τ))).im = z.im := by
  obtain ⟨m,h⟩ := cyl_eq.mp (cyl_log (cyl_nonzero (z-S.τ)))
  simp [sheet,h]

theorem ann_point (hp : p ∈ S.window) :
    S.annPoint (S.toAnn p) = S.point p := by
  have h : S.sheet (cyl (p.1-S.τ)) ∈ S.strip := by
    unfold strip
    simp only [mem_ofPred_eq,S.height_lift]
    exact hp.1
  have he : S.base (S.sheet (cyl (p.1-S.τ))) = S.base p.1 := by
    rw [S.proj_sheet,S.proj_cyl,map_sub,S.tau,sub_zero]
  exact (S.point_eq (p := (S.sheet (cyl (p.1-S.τ)),p.2)) ⟨h,hp.2⟩ hp).mpr
    ⟨he,.inl ⟨S.height_lift _,rfl⟩⟩

theorem to_ann_sheet (h : ζ ≠ 0) : S.toAnn (S.sheet ζ,w) = (ζ,w) :=
  Prod.ext (S.cylinder_sheet h) rfl

theorem down_ann {D : Set ℂ} (h : S.Thin D) (hp : p ∈ D ×ˢ S.f.source) :
    S.down (S.annPoint p) = S.projection p.1 := by
  rw [annPoint,S.down_point (p := (S.sheet p.1,p.2)) ⟨h.inside _ hp.1,hp.2⟩]
  exact S.proj_sheet _

theorem injective_ann {D : Set ℂ} (h : S.Thin D) : InjOn S.annPoint (D ×ˢ S.f.source) := by
  intro p hp q hq he
  have h1 : p.1 = q.1 := S.injective_proj h hp.1 hq.1
    ((S.down_ann h hp).symm.trans ((congrArg S.down he).trans (S.down_ann h hq)))
  have h2 := (S.point_eq (p := (S.sheet p.1,p.2)) (q := (S.sheet q.1,q.2))
    ⟨h.inside _ hp.1,hp.2⟩ ⟨h.inside _ hq.1,hq.2⟩).mp he
  have hh := S.related_fiber (p := (S.sheet p.1,p.2)) (q := (S.sheet q.1,q.2)) h2 (congrArg S.sheet h1)
  have h3 := congrArg Prod.snd hh
  exact Prod.ext h1 h3

theorem ann_image {D : Set ℂ} (h : S.Thin D) {B : Set (ℂ × ℂ)} (hb : B ⊆ D ×ˢ S.f.source) :
    S.annPoint '' B = S.point '' (S.window ∩ S.toAnn ⁻¹' B) := by
  ext x
  constructor
  · rintro ⟨⟨ζ,t⟩,ht,rfl⟩
    have hv := hb ht
    refine ⟨(S.sheet ζ,t),⟨⟨h.inside _ hv.1,hv.2⟩,?_⟩,rfl⟩
    rwa [mem_preimage,S.to_ann_sheet (h.nonzero _ hv.1)]
  · rintro ⟨p,⟨hp,hq⟩,rfl⟩
    exact ⟨_,hq,S.ann_point hp⟩

theorem ann_open {D : Set ℂ} (h : S.Thin D) {B : Set (ℂ × ℂ)}
    (hb : B ⊆ D ×ˢ S.f.source) (ho : IsOpen B) : IsOpen (S.annPoint '' B) := by
  rw [S.ann_image h hb]
  exact S.point_open (S.open_window.inter (ho.preimage (by unfold toAnn cyl; fun_prop)))
    inter_subset_left

end Data

end
end ANNS.ChapterIV.Suspension
