module

public import ANNS.ChapterII.GoodDegreeDetection

/-! # ANNS II.3.85. Independence of the choice of a good cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval DegreeOne

variable {κ : Type u} {V : κ → Opens X} (hu : iSup U = ⊤) (h : Good U)
    (hv : iSup V = ⊤) (g : Good V)

/-- The representatives can use unrelated good covers. Their intersections
with one another need not be contractible or even connected. -/
theorem same_singular_class (c b : SingularCycles X G)
    (e : singularToSheaf hu h G 1 (singularClass c) =
      singularToSheaf hv g G 1 (singularClass b)) : singularClass c = singularClass b := by
  apply loopValue_ext
  intro x γ
  rw [loopValue_class,loopValue_class]
  obtain ⟨a,ha,hb⟩ := cl_surj (F := GX X G) (U := V) (n := 1)
    (singularToCech hv g G 1 (singularClass b))
  have E : singularToSheaf hu h G 1 (singularClass c) =
      kappa (GX X G) 1 hv (cl a ha) := e.trans (congrArg (kappa (GX X G) 1 hv) hb.symm)
  obtain ⟨r,hr⟩ := covers hv x
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs,he⟩ := loop_formula hu h hv a ha c E r hr γ
  exact he.trans (oriented_sum b a t j hv g ha hb.symm γ n h₀ h₁ (hj.trans hj'.symm) ht hs).symm

theorem proposition_3_81_one_independent (G : Type u) [AddCommGroup G] :
    proposition_3_81_one hu h G = proposition_3_81_one hv g G := by
  apply AddEquiv.ext
  intro z
  obtain ⟨c,hc⟩ := representative (proposition_3_81_one hu h G z)
  obtain ⟨b,hb⟩ := representative (proposition_3_81_one hv g G z)
  rw [← hc,← hb]
  apply same_singular_class hu h hv g c b
  rw [hc,hb]
  exact ((proposition_3_81_one hu h G).symm_apply_apply z).trans
    ((proposition_3_81_one hv g G).symm_apply_apply z).symm

theorem singularToSheaf_one_independent (G : Type u) [AddCommGroup G] :
    singularToSheaf hu h G 1 = singularToSheaf hv g G 1 :=
  congrArg (fun e ↦ e.symm.toAddMonoidHom) (proposition_3_81_one_independent hu h hv g G)

end ANNS.ChapterII.OrderedCech.TopologicalComparison
