module

public import ANNS.ChapterII.CompactMVNatural

/-! # ANNS II.3.74. Fine resolutions and compactly supported lifts of the prescribed sign -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

variable (F : SheafOfModules.{u} R)

theorem piece (s : CS R F ⊤) (e : F ⟶ F) (h : endSupport R F e ⊆ U) :
    e.val.app (op ⊤) s.val ∈ CS R F U := by
  refine ⟨s.property.1.of_isClosed_subset (supp_closed R _) (supp_image R e _),?_⟩
  intro x hx
  apply h
  by_contra hn
  apply hx
  rw [← mapFamily_eq R e s.val x trivial,mapFamily,zero_off_support R F e hn]
  rfl

theorem fine_lifts (h : U ⊔ V = ⊤) (hf : IsFine R F) (s : CS R F ⊤) :
    ∃ (a b : F ⟶ F) (u : CS R F U) (v : CS R F V),
      endSupport R F a ⊆ U ∧ endSupport R F b ⊆ V ∧
      u.val = a.val.app (op ⊤) s.val ∧ v.val = -b.val.app (op ⊤) s.val ∧
      u.val - v.val = s.val := by
  obtain ⟨a,b,ha,hb,hs⟩ := MayerVietoris.two_pieces R F h hf
  refine ⟨a,b,⟨_,piece R F s a ha⟩,-(⟨_,piece R F s b hb⟩ : CS R F V),ha,hb,rfl,rfl,?_⟩
  change a.val.app (op ⊤) s.val - -b.val.app (op ⊤) s.val = s.val
  rw [sub_neg_eq_add]
  apply sec_ext R F
  intro x hx
  have he (u v : Sec R F ⊤) :
      family R F (u+v) x = family R F u x + family R F v x := by
    rw [family_eq R F _ x hx,family_eq R F u x hx,family_eq R F v x hx]
    exact map_add (TopCat.Presheaf.germ F.val.presheaf ⊤ x hx).hom u v
  rw [he,← mapFamily_eq R a s.val x hx,← mapFamily_eq R b s.val x hx]
  exact hs _ _

theorem fine_row (h : U ⊔ V = ⊤) (hf : IsFine R F) : (row R F U V).ShortExact := by
  apply row_split
  intro s
  obtain ⟨_,_,u,v,_,_,_,_,he⟩ := fine_lifts R F h hf s
  exact ⟨u,v,he⟩

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

theorem fine_shortExact (h : U ⊔ V = ⊤) (hf : ∀ i, IsFine R (K.X i)) :
    (mv R K U V).ShortExact :=
  exact_from_rows R K fun i ↦ fine_row R _ h (hf i)

theorem connecting_formula (h : U ⊔ V = ⊤) (hf : ∀ i, IsFine R (K.X i))
    (i : ℕ) (c : (onOpen R K ⊤).X i) (hc : (onOpen R K ⊤).d i (i+1) c = 0)
    (b : (mv R K U V).X₂.X i) (hb : (mv R K U V).g.f i b = c) :
    ∃ (a : (onOpen R K (U ⊓ V)).X (i+1)) (ha : (onOpen R K (U ⊓ V)).d (i+1) (i+2) a = 0),
      (mv R K U V).f.f (i+1) a = (mv R K U V).X₂.d i (i+1) b ∧
      (fine_shortExact R K h hf).δ i (i+1) rfl
        (MayerVietoris.cocycleClass _ i c hc) = MayerVietoris.cocycleClass _ (i+1) a ha :=
  MayerVietoris.connecting_formula _ (fine_shortExact R K h hf) i c hc b hb

end CompactMV

end SheafModules

end ANNS.ChapterII
