module

public import ANNS.ChapterII.SmoothModulesFine
public import ANNS.ChapterII.DerivedDimensionShift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # II.3.108. Lifting the identity in a sheaf of modules

For any scalar function sheaf with subordinate partitions of unity,
global sections preserve epimorphisms by II.3.63 and II.3.64. This gives
the identity-lifting step for a sheaf representing Hom, and unconditionally
proves projectivity of arbitrary free sheaves over these rings.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite SheafOfModules

namespace ANNS.ChapterII.Splitting

open SheafModules FunctionRegularity

universe u

variable {X : TopCat.{u}} [ParacompactSpace X] [T2Space X] {P : FunctionRegularity X}
    (hp : P.Partitions)

omit [T2Space X] [ParacompactSpace X] in
/-- The only obstruction group needed by II.3.108 is the first cohomology
of the kernel. This implication holds for arbitrary module sheaves. -/
theorem epi_of_H1_zero {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : ShortComplex (SheafOfModules.{u} R)} (hs : S.ShortExact)
    (h : IsZero ((sheafCohomology X R ⊤ 1).obj S.X₁)) :
    Function.Surjective (S.g.val.app (op ⊤)) := by
  let F := SheafOfModules.evaluation.{u} R (op ⊤)
  have : F.Additive := by
    unfold F SheafOfModules.evaluation
    infer_instance
  exact (ModuleCat.epi_iff_surjective (F.map S.g)).mp
    ((proposition_3_47_iii_zero F hs).2.2.1.epi h)

include hp

theorem global_epi {M N : SheafOfModules.{u} P.sheaf} (q : M ⟶ N) [Epi q] :
    Function.Surjective (q.val.app (op ⊤)) := by
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hs : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel q)
  have hf := fine_of_partitions P hp S.X₁
  exact epi_of_H1_zero hs ((proposition_3_63_iii _ _ hf).2 1 (by decide))

/-- The Hom-sheaf step uses a representation by global sections and
compatibility with postcomposition. The epimorphism is on sheaves. -/
theorem lift_identity {E Q A B : SheafOfModules.{u} P.sheaf}
    (q : E ⟶ Q) (p : A ⟶ B) [Epi p]
    (hA : (Q ⟶ E) ≃ A.val.obj (op ⊤)) (hB : (Q ⟶ Q) ≃ B.val.obj (op ⊤))
    (post : ∀ t, hB (t ≫ q) = p.val.app (op ⊤) (hA t)) :
    ∃ s : Q ⟶ E, s ≫ q = 𝟙 Q := by
  obtain ⟨a,ha⟩ := global_epi hp p (hB (𝟙 Q))
  refine ⟨hA.symm a,hB.injective ?_⟩
  rw [post,Equiv.apply_symm_apply,ha]

theorem sections_epi {M N : SheafOfModules.{u} P.sheaf} (q : M ⟶ N) [Epi q] :
    Function.Surjective (sectionsMap q) := by
  intro s
  obtain ⟨t,ht⟩ := global_epi hp q (s.val (op ⊤))
  let r (U : (Opens X)ᵒᵖ) : op (⊤ : Opens X) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
  refine ⟨PresheafOfModules.sectionsMk (M := M.val) (fun U ↦ M.val.map (r U) t) ?_,?_⟩
  · intro U V f
    rw [← PresheafOfModules.map_comp_apply]
    rw [Subsingleton.elim (r U ≫ f) (r V)]
  · apply PresheafOfModules.sections_ext
    intro U
    change q.val.app U (M.val.map (r U) t) = s.val U
    rw [PresheafOfModules.naturality_apply,ht]
    exact PresheafOfModules.sections_property s (r U)

theorem free_projective (I : Type u) : Projective (free (R := P.sheaf) I) where
  factors {E Q} f q _ := by
    choose t ht using fun i ↦ sections_epi hp q (Q.freeHomEquiv f i)
    refine ⟨E.freeHomEquiv.symm t,?_⟩
    rw [freeHomEquiv_symm_comp,show (fun i ↦ sectionsMap q (t i)) = Q.freeHomEquiv f from funext ht]
    exact Equiv.symm_apply_apply _ _

theorem split_free {E Q : SheafOfModules.{u} P.sheaf} (q : E ⟶ Q) [Epi q]
    {I : Type u} (e : Q ≅ free I) : ∃ s : Q ⟶ E, s ≫ q = 𝟙 Q := by
  have : Projective Q := Projective.of_iso e.symm (free_projective hp I)
  exact Projective.factors (𝟙 Q) q

theorem split_retract {E Q : SheafOfModules.{u} P.sheaf} (q : E ⟶ Q) [Epi q]
    {I : Type u} (i : Q ⟶ free I) (r : free I ⟶ Q) (h : i ≫ r = 𝟙 Q) :
    ∃ s : Q ⟶ E, s ≫ q = 𝟙 Q := by
  have : Projective (free (R := P.sheaf) I) := free_projective hp I
  obtain ⟨t,ht⟩ := Projective.factors r q
  exact ⟨i ≫ t,by rw [Category.assoc,ht,h]⟩

end ANNS.ChapterII.Splitting
