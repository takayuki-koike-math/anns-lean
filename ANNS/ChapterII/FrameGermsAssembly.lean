module

public import ANNS.ChapterII.FrameGermsCriterion

/-! # ANNS II.3.103. Choose coefficients locally around each point and glue by uniqueness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FrameGerms

open Modules Descent Descent.Frame Twist.LocalCoordinates
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D W : Opens X}
    {M N : Modules.Mod X} {x : X} {I : Type u} [Fintype I]

namespace Data
variable (p : Data M U I)

theorem local_combination (k : V ≤ U) (s : sec M V) (hv : x ∈ V) :
    ∃ (D : Opens X) (l : D ≤ V), x ∈ D ∧
      ∃ a : I → R X D, p.combine (l.trans k) a = resM l s := by
  let v := (p.atPoint x (k hv)).repr (germ M hv s)
  obtain ⟨T,m,ht,b,hb⟩ := simultaneous hv (fun j ↦ v j)
  have he : germ M ht (p.combine (m.trans k) b) = germ M hv s := by
    apply (p.atPoint x (k hv)).repr.injective
    ext i
    exact (p.germ_coord (m.trans k) ht b i).trans (hb i)
  obtain ⟨D,hd,l,n,hn⟩ := TensorStalk.equal_after ht hv _ _ he
  rw [p.combine_res] at hn
  exact ⟨D,n,hd,_,hn⟩

theorem combine_surjective (k : V ≤ U) : Function.Surjective (p.combine k) := by
  intro s
  choose D m h a ha using fun y : V ↦ p.local_combination k s y.property
  have cover : V ≤ iSup D := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y,hy⟩,h ⟨y,hy⟩⟩
  have he (x y : V) :
      resR (inf_le_left : D x ⊓ D y ≤ D x) ∘ a x = resR inf_le_right ∘ a y := by
    apply p.combine_injective (inf_le_left.trans ((m x).trans k))
    rw [← p.combine_res ((m x).trans k),← p.combine_res ((m y).trans k),ha,ha,res_comp,res_comp]
  have hc (i : I) : ∃ b : R X V, ∀ y, resR (m y) b = a y i :=
    (X.sheaf.existsUnique_gluing' D V (fun y ↦ homOfLE (m y)) cover
      (fun y ↦ a y i) (fun x y ↦ congrFun (he x y) i)).exists
  choose b hb using hc
  refine ⟨b,?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (X := X.carrier)
    ((SheafOfModules.toSheaf.{u} (ring X)).obj M) D V (fun y ↦ homOfLE (m y)) cover
  intro y
  change resM (m y) (p.combine k b) = resM (m y) s
  rw [p.combine_res,show resR (m y) ∘ b = a y from funext (fun i ↦ hb i y),ha]

end Data

end ANNS.ChapterII.Ringed.FrameGerms
