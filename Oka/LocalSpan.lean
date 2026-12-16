module

public import Oka.OpenGeneration
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-! The span of generating sections covers every section. Factor the free morphism through the sheaf of local linear combinations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.SiteSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable {R : Sheaf J RingCat} (M : SheafOfModules R)

variable {I : Type} (s : I → M.sections)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
theorem span_pull {U V : C} (f : V ⟶ U) (t : M.val.obj (op U)) :
    (spanSieve M s U t).pullback f = spanSieve M s V (res M f t) := by
  ext W g
  rw [Sieve.pullback_apply]
  change M.val.map (g ≫ f).op t ∈ _ ↔ M.val.map g.op (M.val.map f.op t) ∈ _
  rw [op_comp,M.val.map_comp_apply]

def localSpan : M.Submodule where
  obj X := {
    carrier := {t | spanSieve M s X.unop t ∈ J X.unop}
    zero_mem' := by
      apply J.superset_covering _ (J.top_mem _)
      intro V f _
      change M.val.map f.op 0 ∈ _
      simp
    add_mem' := by
      intro a b ha hb
      apply J.superset_covering _ (J.intersection_covering ha hb)
      intro V f hf
      change M.val.map f.op (a + b) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hf.1 hf.2
    smul_mem' := by
      intro r a ha
      apply J.superset_covering _ ha
      intro V f hf
      change M.val.map f.op (r • a) ∈ _
      simpa using Submodule.smul_mem _ (R.obj.map f.op r) hf }
  map := by
    intro X Y i t ht
    have h := J.pullback_stable i.unop (show spanSieve M s X.unop t ∈ J X.unop from ht)
    rw [span_pull] at h
    exact h
  isSheaf := by
    intro X t ht
    apply J.transitive ht
    intro Y f hf
    rw [span_pull]
    exact hf

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
theorem span_mem {X : Cᵒᵖ} {t : M.val.obj X}
    (ht : t ∈ Submodule.span (R.obj.obj X)
      (show Set (M.val.obj X) from Set.range (fun i => (s i).val X))) :
    t ∈ (localSpan M s).obj X := by
  have h : (spanSieve M s X.unop t) (𝟙 _) := by
    change M.val.map (𝟙 X.unop).op t ∈ _
    simpa using ht
  apply J.superset_covering _ (J.top_mem _)
  intro V f _
  simpa using (spanSieve M s X.unop t).downward_closed h f

theorem span_cover (G : M.GeneratingSections) (U : C)
    (t : M.val.obj (op U)) : spanSieve M G.s U t ∈ J U := by
  let N := localSpan M G.s
  let y : G.I → N.toSheafOfModules.sections := fun i =>
    PresheafOfModules.sectionsMk
      (fun X => (show (N.toSubmodule.obj X) from
        ⟨(G.s i).val X,span_mem M G.s (Submodule.subset_span ⟨i,rfl⟩)⟩))
      (by intro X Y f; exact Subtype.ext ((G.s i).property f))
  have fac : N.toSheafOfModules.freeHomEquiv.symm y ≫ N.ι =
      M.freeHomEquiv.symm G.s := by
    apply M.freeHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    funext i
    change SheafOfModules.sectionsMap (N.toSheafOfModules.freeHomEquiv.symm y ≫ N.ι)
      (SheafOfModules.freeSection i) = _
    rw [SheafOfModules.sectionsMap_comp,
        SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
    rfl
  have hep : Epi N.ι := epi_of_epi_fac fac
  have hi := isIso_of_mono_of_epi N.ι
  let x := (inv N.ι).val.app (op U) t
  have he : N.ι.val.app (op U) x = t :=
    congrArg (fun g : M ⟶ M => g.val.app (op U) t) (IsIso.inv_hom_id N.ι)
  rw [← he]
  exact (show (N.toSubmodule.obj (op U)) from x).property

end

end Oka.SiteSections
