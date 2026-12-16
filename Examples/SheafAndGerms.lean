import ANNS.ChapterII.ConstantGluingObstruction
import ANNS.ChapterII.EtaleSectionEquivalence
import ANNS.ChapterII.SubsheafImages
import ANNS.ChapterII.HolomorphicStalkAtOrigin
import ANNS.ChapterII.ExponentialNotSurjective

open CategoryTheory TopologicalSpace Opposite ANNS.ChapterII
universe u

variable {X : TopCat.{u}} (F : X.Sheaf (Type u)) {U V : Opens X}

example (f : F.obj.obj (op U)) (x : U) :
    (remark_3_57 F U f).val x = F.presheaf.germ U x x.property f :=
  remark_3_57_germ _ _ _ _

example (i : V ⟶ U) (f : F.obj.obj (op U)) (x : V) :
    (remark_3_57 F V (F.obj.map i.op f)).val x = (remark_3_57 F U f).val (i x) :=
  remark_3_57_restrict _ _ _ _ _

example (σ : ContinuousGerms F U) : ∃! f, remark_3_57 F U f = σ :=
  ⟨(remark_3_57 F U).symm σ, (remark_3_57 F U).apply_symm_apply σ,
    fun _ h ↦ (remark_3_57 F U).injective (h.trans ((remark_3_57 F U).apply_symm_apply σ).symm)⟩

open AnnularExponential

example : Epi exponential ∧ ¬ Function.Surjective (exponential.hom.app (op ⊤)) :=
  remark_3_60_counterexample

example : ¬ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f domain ∧ ∀ z ∈ domain, Complex.exp (f z) = z :=
  exercise_II_2_ii
