module

public import ANNS.ChapterIII.KazamaOpenObstruction
public import ANNS.ChapterIII.BumpSplitting

/-! # ANNS III.2.203. From global vanishing to a two-open decomposition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext
variable {Y : TopCat.{0}} (F : AbSheaf Y) {U V : Opens Y}

/-- The free sheaf of the maximal open is a retract of the constant integer sheaf.
Only the retraction is needed to transport vanishing. -/
theorem top_retract (X : TopCat.{0}) :
    ∃ (i : generator (⊤ : Opens X) ⟶ BaseMap.integers X)
      (p : BaseMap.integers X ⟶ generator (⊤ : Opens X)), i ≫ p = 𝟙 _ := by
  let G := generator (⊤ : Opens X)
  let Z := BaseMap.integers X
  let i : G ⟶ Z := (sectionsEquiv ⊤ Z).symm (BaseMap.atTop Z (BaseMap.one X))
  let s := sectionsEquiv (⊤ : Opens X) G (𝟙 G)
  obtain ⟨p,hp⟩ := (Ext.mk₀_bijective Z G).2 ((BaseMap.atTop G).symm s)
  refine ⟨i,p,(sectionsEquiv ⊤ G).injective ?_⟩
  rw [sections_naturality,show sectionsEquiv ⊤ Z i = _ from (sectionsEquiv ⊤ Z).apply_symm_apply _]
  have hn : p.hom.app (op ⊤) (BaseMap.atTop Z (BaseMap.one X)) =
      BaseMap.atTop G (Sheaf.H.map p 0 (BaseMap.one X)) :=
    Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens X)) p _
  rw [hn,Sheaf.H.map_apply,BaseMap.one,Ext.mk₀_id_comp,hp]
  exact (BaseMap.atTop G).apply_symm_apply s

theorem ambient_vanish {n : ℕ} (h : Subsingleton (Hs F n)) :
    Subsingleton (Along.ambient F ⊤ n) := by
  obtain ⟨i,p,e⟩ := top_retract Y
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hz := h.elim ((Ext.mk₀ p).comp x (zero_add n)) 0
  have ht := congrArg (fun u : Hs F n => (Ext.mk₀ i).comp u (zero_add n)) hz
  rw [← Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,e,Ext.mk₀_id_comp,Ext.comp_zero] at ht
  exact ht

theorem split_two (c : U ⊔ V = ⊤) (h : Subsingleton (Hs F 1)) (s : S F.obj (U ⊓ V)) :
    ∃ (l : S F.obj U) (r : S F.obj V),
      res F.obj (inf_le_right : U ⊓ V ≤ V) r - res F.obj (inf_le_left : U ⊓ V ≤ U) l = s := by
  have h₀ : Subsingleton (Along.ambient F (U ⊔ V) 1) := c.symm ▸ ambient_vanish F h
  obtain ⟨a,b,e⟩ := (obstruction_eq_zero (F := F) (U := U) (V := V) (-s)).mp (h₀.elim _ _)
  exact ⟨a,b,by rw [← neg_sub,e,neg_neg]⟩

end ANNS.ChapterIII.Kazama.Potentials

