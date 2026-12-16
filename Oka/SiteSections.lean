module

public import Oka.Coherent
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section
/-! Finite free module sheaves have actual finite coordinate vectors of
sections by the coproduct universal property. -/
section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable (R : Sheaf J RingCat)
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev res {R : Sheaf J RingCat} (M : SheafOfModules R) {U V : C} (h : V ⟶ U)
    (s : M.val.obj (op U)) : M.val.obj (op V) := M.val.map h.op s

def freeProjection (i : I) : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
  Sigma.desc (fun j => if j = i then 𝟙 _ else 0)

omit [Fintype I] in
@[simp] theorem free_inclusion_projection (i j : I) :
    SheafOfModules.ιFree j ≫ freeProjection R i = if j = i then 𝟙 _ else 0 := by
  exact Sigma.ι_comp_desc (fun j => if j = i then 𝟙 _ else 0) j

theorem free_sum_identity :
    (∑ i : I, freeProjection R i ≫ SheafOfModules.ιFree i) =
      𝟙 (SheafOfModules.free (R := R) I) := by
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I)
  intro j
  change SheafOfModules.ιFree j ≫ (∑ i, freeProjection R i ≫ SheafOfModules.ιFree i) =
    SheafOfModules.ιFree j ≫ 𝟙 _
  rw [Preadditive.comp_sum, Category.comp_id]
  calc
    _ = ∑ i : I, (if j = i then 𝟙 _ else 0) ≫ SheafOfModules.ιFree (R := R) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc, free_inclusion_projection]
    _ = SheafOfModules.ιFree j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [ite_eq_right (Ne.symm hij), zero_comp]
      · intro h
        exact (h (Finset.mem_univ j)).elim

abbrev freeCoordinate (U : C) (i : I)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) : R.obj.obj (op U) :=
  (freeProjection R i).val.app (op U) x

def freeBasisSection (U : C) (i : I) : (SheafOfModules.free (R := R) I).val.obj (op U) :=
  (SheafOfModules.ιFree (R := R) i).val.app (op U) (1 : R.obj.obj (op U))

omit [Fintype I] [DecidableEq I] in
theorem freeSection_eq_basis (U : C) (i : I) :
    (SheafOfModules.freeSection (R := R) i).val (op U) = freeBasisSection R U i := rfl

omit [Fintype I] [DecidableEq I] in
theorem inclusion_apply (U : C) (i : I) (r : R.obj.obj (op U)) :
    (SheafOfModules.ιFree (R := R) i).val.app (op U) r =
      r • freeBasisSection R U i := by
  rw [freeBasisSection, ← map_smul]
  simp only [smul_eq_mul, mul_one]

theorem free_section_decomposition (U : C)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) :
    x = ∑ i, freeCoordinate R U i x • freeBasisSection R U i := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  have hsum (f : I → (SheafOfModules.free (R := R) I ⟶ SheafOfModules.free (R := R) I)) :
      (∑ i, f i).val.app (op U) x = ∑ i, (f i).val.app (op U) x := by
    change (F.map (∑ i, f i)).hom x = ∑ i, (F.map (f i)).hom x
    rw [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  have he := congrArg
    (fun f : SheafOfModules.free (R := R) I ⟶ SheafOfModules.free (R := R) I =>
      f.val.app (op U) x) (free_sum_identity (I := I) R)
  rw [hsum] at he
  change (∑ i, (SheafOfModules.ιFree (R := R) i).val.app (op U)
    (freeCoordinate R U i x)) = x at he
  exact he.symm.trans (Finset.sum_congr rfl (fun i _ => inclusion_apply R U i _))

omit [Fintype I] in
theorem freeCoordinate_basis (U : C) (i j : I) :
    freeCoordinate R U i (freeBasisSection R U j) = if j = i then 1 else 0 := by
  have h := congrArg (fun f : SheafOfModules.unit R ⟶ SheafOfModules.unit R =>
    f.val.app (op U) (1 : R.obj.obj (op U))) (free_inclusion_projection R i j)
  change freeCoordinate R U i (freeBasisSection R U j) = _ at h
  split_ifs with hij
  · simpa only [hij, ite_true, SheafOfModules.id_val, PresheafOfModules.id_app,
      ModuleCat.id_apply] using h
  · have hz : (0 : SheafOfModules.unit R ⟶ SheafOfModules.unit R).val.app (op U) = 0 :=
      (SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)).map_zero _ _
    simpa [hij, hz] using h

theorem free_section_ext (U : C)
    (x y : (SheafOfModules.free (R := R) I).val.obj (op U))
    (h : ∀ i, freeCoordinate R U i x = freeCoordinate R U i y) : x = y := by
  rw [free_section_decomposition R U x, free_section_decomposition R U y]
  exact Finset.sum_congr rfl (fun i _ => by rw [h i])

theorem freeHom_apply (M : SheafOfModules R)
    (φ : SheafOfModules.free (R := R) I ⟶ M) (U : C)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) :
    φ.val.app (op U) x =
      ∑ i, freeCoordinate R U i x • φ.val.app (op U) (freeBasisSection R U i) := by
  conv_lhs => rw [free_section_decomposition R U x]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_smul _ _ _)

omit [Fintype I] [DecidableEq I] in
theorem freeBasis_res {U V : C} (h : V ⟶ U) (i : I) :
    res (SheafOfModules.free (R := R) I) h (freeBasisSection R U i) =
      freeBasisSection R V i :=
  (SheafOfModules.freeSection (R := R) i).property h.op

omit [Fintype I] [DecidableEq I] in
theorem freeHom_basis_res (M : SheafOfModules R)
    (φ : SheafOfModules.free (R := R) I ⟶ M) {U V : C} (h : V ⟶ U) (i : I) :
    res M h (φ.val.app (op U) (freeBasisSection R U i)) =
      φ.val.app (op V) (freeBasisSection R V i) := by
  have he := congrArg (fun f => f (freeBasisSection R U i)) (φ.val.naturality h.op)
  change φ.val.app (op V) (res (SheafOfModules.free (R := R) I) h (freeBasisSection R U i)) =
    res M h (φ.val.app (op U) (freeBasisSection R U i)) at he
  rw [freeBasis_res] at he
  exact he.symm

omit [Fintype I] in
theorem freeCoordinate_res {U V : C} (h : V ⟶ U) (i : I)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) :
    freeCoordinate R V i (res (SheafOfModules.free (R := R) I) h x) =
      R.obj.map h.op (freeCoordinate R U i x) :=
  congrArg (fun f => f x) ((freeProjection R i).val.naturality h.op)

end
end Oka.SiteSections
end

/-! Actual sectionwise kernels of module sheaf morphisms. -/
section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable {R : Sheaf J RingCat}
variable {M N : SheafOfModules R} (φ : M ⟶ N)

abbrev kernelInclusion (U : C) := ((kernel.ι φ).val.app (op U)).hom

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
theorem kernelInclusion_injective (U : C) :
    Function.Injective (kernelInclusion φ U) := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  have : Mono (F.map (kernel.ι φ)) := inferInstance
  exact (ModuleCat.mono_iff_injective (F.map (kernel.ι φ))).mp inferInstance

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
theorem kernelInclusion_condition (U : C) (s : (kernel φ).val.obj (op U)) :
    φ.val.app (op U) (kernelInclusion φ U s) = 0 := by
  exact congrArg (fun f : kernel φ ⟶ N => f.val.app (op U) s) (kernel.condition φ)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
theorem exists_kernelSection (U : C) (s : M.val.obj (op U))
    (hs : φ.val.app (op U) s = 0) :
    ∃ t : (kernel φ).val.obj (op U), kernelInclusion φ U t = s := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  let e := PreservesKernel.iso F φ ≪≫ ModuleCat.kernelIsoKer (F.map φ)
  let v : (F.map φ).hom.ker := ⟨s, hs⟩
  refine ⟨e.inv v, ?_⟩
  have he : e.hom ≫ ModuleCat.ofHom (F.map φ).hom.ker.subtype = F.map (kernel.ι φ) := by
    simp only [e, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact congrArg (fun f => f v) (show e.inv ≫ F.map (kernel.ι φ) =
    ModuleCat.ofHom (F.map φ).hom.ker.subtype by rw [← he]; simp)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
theorem kernelInclusion_res {U V : C} (h : V ⟶ U)
    (s : (kernel φ).val.obj (op U)) :
    kernelInclusion φ V (res (kernel φ) h s) = res M h (kernelInclusion φ U s) := by
  exact congrArg (fun f => f s) ((kernel.ι φ).val.naturality h.op)

end
end Oka.SiteSections
end

/-! Sectionwise generation on an arbitrary ringed site. -/
section
open Set CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable {R : Sheaf J RingCat} (M : SheafOfModules R)

def sectionOver (U : C) (s : M.val.obj (op U)) : (M.over U).sections :=
  PresheafOfModules.sectionsMk
    (fun V => res M V.unop.hom s)
    (by
      intro V W f
      change M.val.map f.unop.left.op (M.val.map V.unop.hom.op s) =
        M.val.map W.unop.hom.op s
      rw [← M.val.map_comp_apply]
      rw [← op_comp, Over.w])

def spanSieve {I : Type} (s : I → M.sections) (U : C)
    (t : M.val.obj (op U)) : Sieve U where
  arrows V f := res M f t ∈ Submodule.span (R.obj.obj (op V))
    (show Set (M.val.obj (op V)) from Set.range (fun i => (s i).val (op V)))
  downward_closed := by
    intro V W f hf g
    change M.val.map (g ≫ f).op t ∈ _
    rw [op_comp, M.val.map_comp_apply]
    apply Submodule.span_induction
      (p := fun x _ => M.val.map g.op x ∈ Submodule.span (R.obj.obj (op W))
        (show Set (M.val.obj (op W)) from Set.range (fun i => (s i).val (op W)))) _ _ _ _ hf
    · rintro _ ⟨i, rfl⟩
      exact ((s i).property g.op).symm ▸ Submodule.subset_span ⟨i, rfl⟩
    · simp
    · intro x y _ _ hx hy
      simpa using Submodule.add_mem _ hx hy
    · intro a x _ hx
      simpa using Submodule.smul_mem _ (R.obj.map g.op a) hx

theorem freeHom_epi_of_covering_span {I : Type} (s : I → M.sections)
    (hs : ∀ (U : C) (t : M.val.obj (op U)), spanSieve M s U t ∈ J U) :
    Epi (M.freeHomEquiv.symm s) := by
  let π := M.freeHomEquiv.symm s
  have hepi : Epi ((SheafOfModules.toSheaf R).map π) := by
    apply (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ _).mp
    constructor
    intro U t
    apply J.superset_covering _ (hs U t)
    intro V f hf
    let φ := (π.val.app (op V)).hom
    have hgen (i : I) : (s i).val (op V) ∈ LinearMap.range φ := by
      refine ⟨(SheafOfModules.freeSection (R := R) i).val (op V), ?_⟩
      exact congrArg (fun a : M.sections => a.val (op V))
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection s i)
    have hspan : res M f t ∈ Submodule.span (R.obj.obj (op V))
        (show Set (M.val.obj (op V)) from Set.range (fun i => (s i).val (op V))) := hf
    exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i)) hspan
  exact (SheafOfModules.toSheaf R).epi_of_epi_map hepi

def generatingSections_of_covering_span {I : Type} (s : I → M.sections)
    (hs : ∀ (U : C) (t : M.val.obj (op U)), spanSieve M s U t ∈ J U) :
    M.GeneratingSections where
  I := I
  s := s
  epi := freeHom_epi_of_covering_span M s hs

end
end Oka.SiteSections
end

/-! Pointwise generation on the slice site of an open subset. -/
section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {Y : Type} [TopologicalSpace Y]
local notation "J" => Opens.grothendieckTopology Y

theorem over_cover_of_local {U : Opens Y} {V : Over U} (S : Sieve V)
    (h : ∀ p ∈ V.left, ∃ (W : Over U) (f : W ⟶ V), S f ∧ p ∈ W.left) :
    S ∈ (J).over U V := by
  rw [GrothendieckTopology.mem_over_iff]
  intro p hp
  obtain ⟨W, f, hf, hpW⟩ := h p hp
  refine ⟨W.left, f.left, ?_, hpW⟩
  exact ⟨W, f, 𝟙 W.left, hf, by simp⟩

theorem twice_over_cover_of_local {U : Opens Y} {V : Over U} {W : Over V}
    (S : Sieve W)
    (h : ∀ p ∈ W.left.left, ∃ (T : Over V) (f : T ⟶ W), S f ∧ p ∈ T.left.left) :
    S ∈ ((J).over U).over V W := by
  rw [GrothendieckTopology.mem_over_iff]
  apply over_cover_of_local
  intro p hp
  obtain ⟨T, f, hf, hpT⟩ := h p hp
  refine ⟨T.left, f.left, ?_, hpT⟩
  exact ⟨T, f, 𝟙 T.left, hf, by simp⟩

variable {R : TopCat.Sheaf RingCat (TopCat.of Y)} {U : Opens Y}

theorem isFiniteType_over_of_generators (M : SheafOfModules (R.over U))
    (h : ∀ p ∈ U, ∃ (V : Over U), p ∈ V.left ∧
      ∃ G : (M.over V).GeneratingSections, G.IsFiniteType) : M.IsFiniteType := by
  classical
  choose V hp G hG using fun p : U => h p p.property
  let σ : M.LocalGeneratorsData := {
    I := U
    X := V
    coversTop := by
      intro W
      apply over_cover_of_local
      intro p hpW
      let q : U := ⟨p, W.hom.le hpW⟩
      let T : Over U := Over.mk (homOfLE
        (show W.left ⊓ (V q).left ≤ U from inf_le_left.trans W.hom.le))
      refine ⟨T, Over.homMk (homOfLE inf_le_left), ?_, hpW, hp q⟩
      exact (Sieve.mem_ofObjects_iff ..).mpr
        ⟨q, ⟨Over.homMk (homOfLE inf_le_right)⟩⟩
    generators := G }
  exact ⟨⟨σ, { isFiniteType := hG }⟩⟩

def overGeneratingSections_of_locally_span (M : SheafOfModules (R.over U))
    (V : Over U) {I : Type} (s : I → M.val.obj (op V))
    (h : ∀ (W : Over V) (t : M.val.obj (op W.left)) (p : Y), p ∈ W.left.left →
      ∃ (T : Over V) (f : T ⟶ W), p ∈ T.left.left ∧
        res M f.left t ∈ Submodule.span ((R.over U).obj.obj (op T.left))
          (Set.range (fun i => res M T.hom (s i)))) :
    (M.over V).GeneratingSections :=
  generatingSections_of_covering_span (M.over V) (fun i => sectionOver M V (s i)) (by
    intro W t
    apply twice_over_cover_of_local
    intro p hp
    obtain ⟨T, f, hpT, hspan⟩ := h W t p hp
    exact ⟨T, f, hspan, hpT⟩)

end
end Oka.SiteSections
end

/-! Finite coordinate vectors as sections. -/
section
open Set CategoryTheory Opposite Limits
namespace Oka.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable (R : Sheaf J RingCat) {I : Type} [Fintype I] [DecidableEq I]

def freeVector (U : C) (a : I → R.obj.obj (op U)) :
    (SheafOfModules.free (R := R) I).val.obj (op U) :=
  ∑ i, a i • freeBasisSection R U i

@[simp] theorem freeCoordinate_vector (U : C) (a : I → R.obj.obj (op U)) (i : I) :
    freeCoordinate R U i (freeVector R U a) = a i := by
  change (freeProjection R i).val.app (op U) (∑ j, a j • freeBasisSection R U j) = _
  simp only [map_sum, map_smul]
  change (∑ j, a j * freeCoordinate R U i (freeBasisSection R U j)) = _
  simp only [freeCoordinate_basis]
  simp

theorem freeVector_res {U V : C} (f : V ⟶ U) (a : I → R.obj.obj (op U)) :
    res (SheafOfModules.free (R := R) I) f (freeVector R U a) =
      freeVector R V (fun i => R.obj.map f.op (a i)) := by
  apply free_section_ext R V
  intro i
  rw [freeCoordinate_res, freeCoordinate_vector, freeCoordinate_vector]

end
end Oka.SiteSections

end
