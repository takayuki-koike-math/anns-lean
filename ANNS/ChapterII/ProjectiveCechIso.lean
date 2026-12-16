module

public import ANNS.ChapterII.ProjectiveCechCycles

/-! # ANNS II.3.119, Injectivity and the Čech comparison isomorphism -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X) (q : ℕ)

theorem compare_injective (hu : iSup U = ⊤)
    (hA : ∀ p, p+1 = q → ML (D ⋙ cochains U p)) (hB : ML (D ⋙ classes U q)) :
    Function.Injective (compare U D (q+1)) := by
  apply (injective_iff_map_eq_zero (compare U D (q+1)).hom).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := cl_surj (F := limit D) (U := U) (n := q+1) z
  have h₀ (i : ℕ) : ∃ b : A (D.obj (op i)) U q,
      d (D.obj (op i)) U q b = cm U (limit.π D (op i)) (q+1) a := by
    have e := compare_apply U D (q+1) (op i) (cl a ha)
    change compare U D (q+1) (cl a ha) = 0 at hz
    rw [hz,map_zero,cl_cm] at e
    exact (cl_zero_iff _ _).mp e.symm
  choose b hb using h₀
  have hd (i : ℕ) : d (D.obj (op i)) U q (difference U D q b i) = 0 := by
    rw [difference_d]
    simp_rw [hb]
    exact projected_difference U D (q+1) a i
  obtain ⟨x,hx,e⟩ := solve_cycles U D q hu hA hB (difference U D q b) hd
  have hc (i : ℕ) : difference U D q (b-x) i = 0 := by rw [difference_sub,e,sub_self]
  obtain ⟨w,hw⟩ := realize_cochains U D q (b-x) hc
  apply (cl_zero_iff a ha).mpr
  refine ⟨w,cochain_ext U D _ (fun i ↦ ?_)⟩
  rw [← d_cm,hw,Pi.sub_apply,map_sub,hb,hx,sub_zero]

/-- At degree q+1 only the Mittag-Leffler conditions on cochains in degrees q,
q-1 (when present), and on cohomology in degree q are required. -/
theorem compare_iso_local (hu : iSup U = ⊤)
    (hA : ML (D ⋙ cochains U q)) (hA' : ∀ p, p+1 = q → ML (D ⋙ cochains U p))
    (hB : ML (D ⋙ classes U q)) : IsIso (compare U D (q+1)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨compare_injective U D q hu hA' hB, compare_surjective U D q hA⟩

theorem remark_3_119_cech (hu : iSup U = ⊤)
    (hA : ∀ p, ML (D ⋙ cochains U p)) (hB : ML (D ⋙ classes U q)) :
    IsIso (compare U D (q+1)) :=
  compare_iso_local U D q hu (hA q) (fun p _ ↦ hA p) hB

def cechLimitIso (hu : iSup U = ⊤)
    (hA : ∀ p, ML (D ⋙ cochains U p)) (hB : ML (D ⋙ classes U q)) :
    AddCommGrpCat.of (Hc (limit D) U (q+1)) ≅ limit (D ⋙ classes U (q+1)) :=
  have := remark_3_119_cech U D q hu hA hB
  asIso (compare U D (q+1))

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
