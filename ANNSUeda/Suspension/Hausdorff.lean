module

public import ANNSUeda.Suspension.OpenProjection

/-! # ANNS IV.7. Closedness of the gluing relation and separation of the surface. -/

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

theorem closed_graph : IsClosed {x : S.window × S.window | S.Related x.1.val x.2.val} := by
  have hb : Continuous (fun t : S.window => S.base t.val.1) :=
    S.lattice.local_homeomorph.continuous.comp continuous_subtypeVal.fst
  have hi : Continuous (fun t : S.window => t.val.1.im) :=
    Complex.continuous_im.comp continuous_subtypeVal.fst
  have hj : Continuous (fun t : S.window => t.val.1.im + S.τ.im) := hi.add continuous_const
  have hw : Continuous (fun t : S.window => t.val.2) := continuous_subtypeVal.snd
  have hf : Continuous (fun t : S.window => S.f t.val.2) :=
    S.f.continuousOn.comp_continuous hw (fun x => x.property.2)
  exact (isClosed_eq (hb.comp continuous_fst) (hb.comp continuous_snd)).inter
    (((isClosed_eq (hi.comp continuous_fst) (hi.comp continuous_snd)).inter
      (isClosed_eq (hw.comp continuous_fst) (hw.comp continuous_snd))).union
    (((isClosed_eq (hi.comp continuous_snd) (hj.comp continuous_fst)).inter
      (isClosed_eq (hw.comp continuous_fst) (hf.comp continuous_snd))).union
    ((isClosed_eq (hi.comp continuous_fst) (hj.comp continuous_snd)).inter
      (isClosed_eq (hw.comp continuous_snd) (hf.comp continuous_fst)))))

instance : T2Space S.Surface := by
  apply t2_iff_isClosed_diagonal.mpr
  have h := (S.open_proj.prodMap S.open_proj).isQuotientMap
    (S.continuous_proj.prodMap S.continuous_proj) (S.onto.prodMap S.onto)
  apply h.isCoinducing.isClosed_preimage.mp
  have he : Prod.map S.proj S.proj ⁻¹' diagonal S.Surface =
      {x : S.window × S.window | S.Related x.1.val x.2.val} := by
    ext x
    exact S.proj_eq _ _
  rw [he]
  exact S.closed_graph

end Data

end
end ANNS.ChapterIV.Suspension
