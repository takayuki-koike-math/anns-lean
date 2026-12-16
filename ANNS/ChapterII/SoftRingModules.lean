module

public import ANNS.ChapterII.SoftRingCutoff

/-! # ANNS II.3.63(iv). Every module over a soft ring sheaf is soft and acyclic -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules.{u} R)

def scaleSection {U : Opens X} (a : R.obj.obj (op ⊤)) (s : Sec R F U) : Sec R F U :=
  R.obj.map (homOfLE (le_top : U ≤ ⊤)).op a • s

theorem scale_germ {U : Opens X} (a : R.obj.obj (op ⊤)) (s : Sec R F U)
    (x : X) (hx : x ∈ U) :
    family R F (scaleSection R F a s) x = scalarGerm R x a • family R F s x := by
  rw [family_eq R F _ x hx,family_eq R F _ x hx]
  have e := TopCat.Presheaf.germ_res_apply R.obj (homOfLE (le_top : U ≤ ⊤)) x hx a
  exact (germ_hom_smul R x F.val U hx (R.obj.map (homOfLE le_top).op a) s).trans
    (congrArg (fun r : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) R.obj x ↦
      r • germAt R F s x hx) e)

theorem soft_of_soft_ring [NormalSpace X] (h : IsSoft R (Regular R)) : IsSoft R F := by
  apply soft_of_cutoffs R F
  intro K hk U hu s
  obtain ⟨a,h₁,h₀⟩ := ring_cutoff R h hk U hu
  refine ⟨scaleSection R F a s,?_,?_⟩
  · intro x hx
    rw [scale_germ R F _ _ x (hu hx),h₁ x hx,one_smul]
  · intro x hx
    filter_upwards [h₀ x hx] with y hy
    by_cases h : y ∈ U
    · rw [scale_germ R F _ _ y h,hy,zero_smul]
    · simp [family,h]

theorem proposition_3_63_iv [ParacompactSpace X] [T2Space X] (h : IsSoft R (Regular R)) :
    IsSoft R F ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X R ⊤ q).obj F) :=
  ⟨soft_of_soft_ring R F h,proposition_3_63_ii R (soft_of_soft_ring R F h)⟩

end SheafModules

end ANNS.ChapterII
