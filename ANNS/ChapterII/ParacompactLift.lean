module

public import ANNS.ChapterII.ParacompactRefinement
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # ANNS II.3.79(iii). Lifting Čech cochains after a refinement -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

/-- On a paracompact Hausdorff space, every cochain with values in the quotient
sheaf lifts along the epimorphism after a single refinement of the whole cover.
The proof uses local surjectivity for each component; a lift on an empty
intersection is supplied by the separatedness of the target sheaf. -/
theorem refine_lift {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    {F G : AbSheaf X} (f : F ⟶ G) [Epi f] {ι : Type u} {U : ι → Opens X}
    (hu : iSup U = ⊤) {n : ℕ} (c : A G U n) :
    ∃ (κ : Type u) (V : κ → Opens X) (_ : iSup V = ⊤) (r : Refinement U V)
      (b : A F V n), cm V f n b = pull G.obj r n c := by
  have hl := (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance
  have localLift (t : Fin (n+1) → ι) (x : X) (hx : x ∈ meet U t) :
      ∃ D : Opens X, x ∈ D ∧ ∃ (i : D ≤ meet U t) (s : S F.obj D),
        f.hom.app (op D) s = res G.obj i (c t) := by
    obtain ⟨V,i,⟨s,hs⟩,hV⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp hl (meet U t) (c t) x hx
    exact ⟨V,hV,i,s,hs⟩
  choose D hD i s hs using localLift
  obtain ⟨V,cv,r,hsim⟩ := simultaneous_refinement hu D hD
  have leg (t : Fin (n+1) → X) : ∃ b : S F.obj (meet V t), f.hom.app (op (meet V t)) b =
      res G.obj (refine_le r t) (c (r.index ∘ t)) := by
    by_cases he : (meet V t : Set X).Nonempty
    · obtain ⟨hx,h⟩ := hsim t he
      let a := s (r.index ∘ t) (t 0) hx
      refine ⟨res F.obj h a,?_⟩
      have nat : f.hom.app (op (meet V t)) (res F.obj h a) =
          res G.obj h (f.hom.app _ a) :=
        ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) a
      rw [nat,show f.hom.app _ a = _ from hs (r.index ∘ t) (t 0) hx,res_res]
    · refine ⟨0,?_⟩
      apply TopCat.Sheaf.eq_of_locally_eq' G (fun _ : PEmpty.{u+1} ↦ ⊥) (meet V t)
        (fun _ ↦ homOfLE bot_le) (fun x hx ↦ (he ⟨x,hx⟩).elim)
      intro e
      exact e.elim
  choose b hb using leg
  exact ⟨X,V,cv,r,b,funext hb⟩

end ANNS.ChapterII.OrderedCech.Comparison
