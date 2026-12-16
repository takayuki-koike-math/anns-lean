module

public import ANNS.ChapterII.ModuleGermRealization
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # ANNS II.3.67. Gluing two module sections -/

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
    {U V W : Opens X} (F : SheafOfModules.{u} R)

def res (h : V ≤ U) : Sec R F U → Sec R F V :=
  F.val.map (homOfLE h).op

theorem res_germ (h : V ≤ U) (s : Sec R F U) {x : X} (hx : x ∈ V) :
    family R F (res R F h s) x = family R F s x := by
  rw [family_eq R F _ x hx,family_eq R F s x (h hx)]
  exact germ_res R F (homOfLE h) s x hx

theorem eq_of_pair (h : U ⊔ V = ⊤) (s t : Sec R F ⊤)
    (hu : res R F (le_top : U ≤ ⊤) s = res R F le_top t)
    (hv : res R F (le_top : V ≤ ⊤) s = res R F le_top t) : s = t := by
  apply sec_ext R F
  intro x hx
  have hm : x ∈ U ⊔ V := by rwa [h]
  rcases hm with hm|hm
  · rw [← res_germ R F le_top s hm,hu,res_germ R F _ t hm]
  · rw [← res_germ R F le_top s hm,hv,res_germ R F _ t hm]

theorem glue_pair (h : U ⊔ V = ⊤) (s : Sec R F U) (t : Sec R F V)
    (e : res R F (inf_le_left : U ⊓ V ≤ U) s = res R F inf_le_right t) :
    ∃ z : Sec R F ⊤, res R F le_top z = s ∧ res R F le_top z = t := by
  classical
  let d : Family R F := fun x ↦ if x ∈ U then family R F s x else family R F t x
  have ha (x : X) (hx : x ∈ U) : d x = family R F s x := ite_eq_left hx
  have hb (x : X) (hx : x ∈ V) : d x = family R F t x := by
    by_cases hu : x ∈ U
    · have hm : x ∈ U ⊓ V := ⟨hu,hx⟩
      rw [ha x hu,← res_germ R F inf_le_left s hm,e,res_germ R F _ t hm]
    · exact ite_eq_right hu
  have hd (x : X) (hx : x ∈ (⊤ : Opens X)) : (rule R F).valid x d := by
    have hm : x ∈ U ⊔ V := by rwa [h]
    rcases hm with hm|hm
    · apply (rule R F).congr (valid_family R F s x hm)
      filter_upwards [U.isOpen.mem_nhds hm] with y hy
      exact (ha y hy).symm
    · apply (rule R F).congr (valid_family R F t x hm)
      filter_upwards [V.isOpen.mem_nhds hm] with y hy
      exact (hb y hy).symm
  obtain ⟨z,hz⟩ := realize R F d hd
  exact ⟨z,sec_ext R F (fun x hx ↦ (res_germ R F _ z hx).trans ((hz x trivial).trans (ha x hx))),
    sec_ext R F (fun x hx ↦ (res_germ R F _ z hx).trans ((hz x trivial).trans (hb x hx)))⟩

end MayerVietoris

end ANNS.ChapterII
