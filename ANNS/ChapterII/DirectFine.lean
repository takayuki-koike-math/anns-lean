module

public import ANNS.ChapterII.DirectFineGerms

/-! # ANNS II.3.102, p. 308. Closed direct images preserve fineness

For a locally finite cover, the same finite set of indices works throughout
a neighbourhood downstairs and simultaneously over its entire preimage.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {ι : Type u} {X Y : RingedSpace.{u}} (f : X ⟶ Y)

private theorem stalk_one {A : Mod X} (x : X) (z : stalkObj (ring X) x A) :
    (stalkMap (ring X) x (𝟙 A)).hom z = z :=
  ConcreteCategory.congr_hom ((stalkFunctor (ring X) x).map_id A) z

private theorem fin_to_sum {A : Mod X} (e : ι → (A ⟶ A)) (S : Finset ι)
    (x : X) (z : stalkObj (ring X) x A)
    (h : ∀ i, x ∈ endSupport (ring X) A (e i) → i ∈ S) :
    (∑ᶠ i, (stalkMap (ring X) x (e i)).hom z) =
      ∑ i ∈ S, (stalkMap (ring X) x (e i)).hom z := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply h
  by_contra hk
  apply hi
  change (stalkMap (ring X) x (e i)).hom z = 0
  rw [zero_off_support (ring X) A (e i) hk]
  rfl

theorem direct_fine {A : Mod X} (hf : IsClosedMap f.hom.base) (ha : IsFine (ring X) A) :
    IsFine (ring Y) ((direct f).obj A) := by
  classical
  intro ι U hl hu
  let V := fun i ↦ (Opens.map f.hom.base).obj (U i)
  have hv : iSup V = ⊤ := by
    apply top_unique
    intro x _
    have h : f.hom.base x ∈ iSup U := hu.symm ▸ (show f.hom.base x ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  obtain ⟨e,he,hs⟩ := ha ι V (hl.preimage_continuous f.hom.base.hom.continuous) hv
  let d := fun i ↦ (direct f).map (e i)
  have hd (i : ι) : endSupport (ring Y) _ (d i) ⊆ U i := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := direct_endSupport f hf (e i) hy
    exact he i hx
  refine ⟨d,hd,?_⟩
  intro y t
  obtain ⟨T,ht,hfin⟩ := hl y
  obtain ⟨B,hb,ho,hy⟩ := mem_nhds_iff.mp ht
  let W : Opens Y := ⟨B,ho⟩
  let S := hfin.toFinset
  have hm (i : ι) (w : Y) (h₁ : w ∈ U i) (h₂ : w ∈ W) : i ∈ S :=
    hfin.mem_toFinset.mpr ⟨w,h₁,hb h₂⟩
  have hall (x : X) (hx : f.hom.base x ∈ W) (z : stalkObj (ring X) x A) :
      (∑ i ∈ S, (stalkMap (ring X) x (e i)).hom z) = (stalkMap (ring X) x (𝟙 A)).hom z :=
    (fin_to_sum e S x z (fun i hi ↦ hm i _ (he i hi) hx)).symm.trans
      ((hs x z).trans (stalk_one x z).symm)
  refine (fin_to_sum d S y t (fun i hi ↦ hm i y (hd i hi) hy)).trans ?_
  refine (direct_sum_on_stalk f e S (𝟙 A) (U := W) hy hall t).trans ?_
  rw [(direct f).map_id]
  exact stalk_one y t

/-- Property (P3) of II.3.101 for each fine term of the resolution in II.3.102. -/
theorem remark_3_102_p3 [T2Space Y] [ParacompactSpace Y] {A : Mod X}
    (hf : IsClosedMap f.hom.base) (ha : IsFine (ring X) A) :
    definition_3_48 (sections Y ⊤) ((direct f).obj A) :=
  (proposition_3_63_iii (ring Y) _ (direct_fine f hf ha)).2

end ANNS.ChapterII.Ringed.Modules
