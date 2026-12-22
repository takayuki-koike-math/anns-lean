module

public import Oka.GrauertWindow
public import ANNSUedaBridge.GermCoefficients

/-! # ANNS IV.6.13. A rank one frame gives a local free presentation with no relations. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext

open Oka.Grauert Oka.Stein Oka.Transfer
namespace LocalFrame
set_option maxHeartbeats 430000
set_option Elab.async false
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y}
    {M : SheafOfModules.{0} A.R} {D U V : Opens Y}

structure Basis (M : SheafOfModules.{0} A.R) (D : Opens Y) where
  sectionVal : Sec M D
  free : ∀ {U : Opens Y} (i : U ≤ D) (a : Oka.Transfer.Coeff A.R U),
    a • rst M i sectionVal = 0 → a = 0
  spans : ∀ {U : Opens Y} (i : U ≤ D) (s : Sec M U) (p : Y), p ∈ U →
    ∃ (W : Opens Y) (k : W ≤ U), p ∈ W ∧
      ∃ a : Oka.Transfer.Coeff A.R W,a • rst M (k.trans i) sectionVal = rst M k s

theorem local_zero (a : Oka.Transfer.Coeff A.R U)
    (h : ∀ p ∈ U,∃ (V : Opens Y) (i : V ≤ U),p ∈ V ∧ ρ A.R i a = 0) : a = 0 := by
  apply A.ext
  intro p
  obtain ⟨V,i,hp,e⟩ := h p.val p.property
  exact (A.res i ⟨p.val,hp⟩ a).symm.trans
    ((congrArg (A.ev ⟨p.val,hp⟩) e).trans ((map_zero _).trans (map_zero _).symm))

def Basis.window (b : Basis (A := A) M D) : Oka.Grauert.Window M D where
  I := Unit
  J := Empty
  L := Empty
  fI := inferInstance
  fJ := inferInstance
  fL := inferInstance
  out := 0
  prev := 0
  repr i a _ := a () • rst M i b.sectionVal
  onto i s p hp := by
    obtain ⟨W,k,h,a,e⟩ := b.spans i s p hp
    exact ⟨W,k,h,fun _ => a,funext (fun j => j.elim),e⟩
  cut_repr i k a _ := by
    refine ⟨funext (fun j => j.elim),?_⟩
    rw [rst_smul,rst_rst]
  linear i g _ k a := by
    refine ⟨funext (fun j => j.elim),?_⟩
    rw [Oka.Grauert.mix,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [rst_smul,rst_rst,mul_smul]
  exact i a _ := by
    constructor
    · intro h p hp
      have e := b.free i _ h
      refine ⟨_,le_rfl,hp,0,?_⟩
      rw [mix_zero,cut_id]
      funext l
      exact e
    intro h
    have e : a () = 0 := by
      apply local_zero (A := A)
      intro p hp
      obtain ⟨W,k,hp',c,hc⟩ := h p hp
      refine ⟨W,k,hp',?_⟩
      have hz := congrFun hc ()
      simp [Oka.Grauert.mix,cut] at hz
      exact hz
    rw [e,zero_smul]

end LocalFrame

end
end ANNS.ChapterIV.GermCohomology
