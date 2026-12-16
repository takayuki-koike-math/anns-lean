module

public import ANNS.ChapterII.MVFunctoriality
public import ANNS.ChapterII.FineSoft

/-! # ANNS II.3.67. Splitting the difference by two fine endomorphisms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {U V : Opens X} (F : SheafOfModules.{u} R)

theorem two_pieces (h : U ⊔ V = ⊤) (hf : IsFine R F) :
    ∃ a b : F ⟶ F, endSupport R F a ⊆ U ∧ endSupport R F b ⊆ V ∧
      ∀ x (z : stalkObj R x F), (stalkMap R x a).hom z + (stalkMap R x b).hom z = z := by
  let W : ULift.{u} Bool → Opens X := fun i ↦ if i.down then U else V
  have hc : iSup W = ⊤ := by
    apply top_unique
    intro x hx
    apply Opens.mem_iSup.mpr
    have hm : x ∈ U ⊔ V := by rwa [h]
    rcases hm with hm|hm
    · exact ⟨⟨true⟩,hm⟩
    · exact ⟨⟨false⟩,hm⟩
  obtain ⟨e,he,hs⟩ := hf _ W (locallyFinite_of_finite _) hc
  refine ⟨e ⟨true⟩,e ⟨false⟩,he _,he _,fun x z ↦ ?_⟩
  have ht := hs x z
  rw [finsum_eq_sum_of_fintype,← Equiv.sum_comp Equiv.ulift.symm,Fintype.sum_bool] at ht
  exact ht

theorem extend_piece {W : Opens X} (e : F ⟶ F) (he : endSupport R F e ⊆ V)
    (hw : U ⊓ V ≤ W) (s : Sec R F W) :
    ∃ t : Sec R F U, ∀ x ∈ U, family R F t x = mapFamily R e (family R F s) x := by
  apply realize
  intro x hx
  by_cases hv : x ∈ V
  · exact map_valid R e (valid_family R F s x (hw ⟨hx,hv⟩))
  · have hn : x ∉ endSupport R F e := fun h ↦ hv (he h)
    have hcl : IsClosed (endSupport R F e) := isClosed_closure
    apply (rule R F).congr (valid_zero R F x)
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with y hy
    rw [mapFamily,zero_off_support R F e hy]
    rfl

theorem fine_lift (h : U ⊔ V = ⊤) (hf : IsFine R F) (s : Sec R F (U ⊓ V)) :
    ∃ (a b : F ⟶ F) (u : Sec R F U) (v : Sec R F V),
      endSupport R F a ⊆ U ∧ endSupport R F b ⊆ V ∧
      (∀ x ∈ U, family R F u x = mapFamily R b (family R F s) x) ∧
      (∀ x ∈ V, family R F v x = mapFamily R a (family R F s) x) ∧
      res R F (inf_le_left : U ⊓ V ≤ U) u - res R F inf_le_right (-v) = s := by
  obtain ⟨a,b,ha,hb,hs⟩ := two_pieces R F h hf
  obtain ⟨u,hu⟩ := extend_piece R F b hb (le_refl (U ⊓ V)) s
  obtain ⟨v,hv⟩ := extend_piece R F a ha (le_of_eq (inf_comm V U)) s
  refine ⟨a,b,u,v,ha,hb,hu,hv,?_⟩
  apply sec_ext R F
  intro x hx
  have hz : res R F (inf_le_right : U ⊓ V ≤ V) (-v) =
      -res R F (inf_le_right : U ⊓ V ≤ V) v := map_neg (F.val.map _).hom v
  rw [hz,sub_neg_eq_add,family_eq R F _ x hx]
  have h₀ (c d : Sec R F (U ⊓ V)) :
      germAt R F (c + d) x hx = family R F c x + family R F d x := by
    rw [family_eq R F c x hx,family_eq R F d x hx]
    exact map_add (TopCat.Presheaf.germ F.val.presheaf _ x hx).hom c d
  rw [h₀,res_germ R F _ _ hx,res_germ R F _ _ hx,hu x hx.1,hv x hx.2,add_comm]
  exact hs _ _

end MayerVietoris

end ANNS.ChapterII
