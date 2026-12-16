module

public import Oka.IdealSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB

/-! Abelian sheaf sections and injectivity. A free sheaf on an open represents its sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000



abbrev AbSheaf (X : Type) [TopologicalSpace X] := TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)

variable {X : Type} [TopologicalSpace X]
abbrev ASec (F : AbSheaf X) (U : Opens X) := ↥(F.obj.obj (op U))
abbrev rr (F : AbSheaf X) {U W : Opens X} (i : W ≤ U) : ASec F U →+ ASec F W :=
  (F.obj.map (homOfLE i).op).hom
abbrev aa {F G : AbSheaf X} (φ : F ⟶ G) (U : Opens X) : ASec F U →+ ASec G U :=
  (φ.hom.app (op U)).hom

variable {F G H : AbSheaf X} {U W T Y : Opens X}

theorem rr_id (F : AbSheaf X) (s : ASec F U) : rr F le_rfl s = s := by
  change F.obj.map (𝟙 _) s = s
  rw [F.obj.map_id]
  rfl

theorem rr_rr (F : AbSheaf X) (j : T ≤ W) (i : W ≤ U) (s : ASec F U) :
    rr F j (rr F i s) = rr F (j.trans i) s := by
  change F.obj.map (homOfLE j).op (F.obj.map (homOfLE i).op s) = _
  rw [← ConcreteCategory.comp_apply,← F.obj.map_comp]
  rfl

theorem rr_aa (φ : F ⟶ G) (i : W ≤ U) (s : ASec F U) :
    rr G i (aa φ U s) = aa φ W (rr F i s) := by
  change G.obj.map (homOfLE i).op (φ.hom.app (op U) s) = _
  rw [← ConcreteCategory.comp_apply,← φ.hom.naturality]
  rfl

theorem aa_zero (S : ShortComplex (AbSheaf X)) (s : ASec S.X₁ U) :
    aa S.g U (aa S.f U s) = 0 := by
  change (S.f ≫ S.g).hom.app (op U) s = 0
  rw [S.zero]
  rfl

theorem aa_lift (φ : F ⟶ G) (hφ : Epi φ) (s : ASec G U) (x : X) (hx : x ∈ U) :
    ∃ W : Opens X, ∃ i : W ≤ U, x ∈ W ∧ ∃ t : ASec F W, aa φ W t = rr G i s := by
  obtain ⟨W,i,ht,hw⟩ := (TopCat.Presheaf.isLocallySurjective_iff φ.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi φ).mpr hφ) U s x hx
  exact ⟨W,i,hw,ht⟩

/-- An injective sheaf of abelian groups is flasque. -/
theorem injective_surj (F : AbSheaf X) [Injective F] (i : W ≤ U) :
    Function.Surjective (rr F i) := by
  let adj := (AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).comp
    (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0})
  let L := (Functor.whiskeringRight (Opens X)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
    AddCommGrpCat.free ⋙ presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  let a := yoneda.map (homOfLE i)
  have hm : Mono (L.map a) := by
    change Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map (homOfLE i)) AddCommGrpCat.free))
    infer_instance
  intro t
  let f : yoneda.obj W ⟶ F.obj ⋙ forget AddCommGrpCat := yonedaEquiv.symm t
  let g : L.obj (yoneda.obj W) ⟶ F := (adj.homEquiv _ F).symm f
  let b := Injective.factorThru g (L.map a)
  refine ⟨yonedaEquiv (adj.homEquiv _ F b),?_⟩
  have h := adj.homEquiv_naturality_left a b
  rw [show L.map a ≫ b = g from Injective.comp_factorThru _ _, show adj.homEquiv _ F g = f
    from (adj.homEquiv _ F).apply_symm_apply _] at h
  exact (yonedaEquiv_naturality (adj.homEquiv _ F b) (homOfLE i)).trans
    ((congrArg yonedaEquiv h.symm).trans ((yonedaEquiv (F := F.obj ⋙ forget AddCommGrpCat) (X := W)).apply_symm_apply t))

end Oka.Cartan
