module

public import Oka.OpenRestriction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! Injectivity as a sheaf of modules implies flasqueness of the underlying
sheaf of abelian groups. Use the free module on a representable presheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Cartan



abbrev under (M : SheafOfModules.{0} R) := (SheafOfModules.toSheaf R).obj M

theorem module_surj (M : SheafOfModules.{0} R) [Injective M] (i : V ≤ U) :
    Function.Surjective (Cartan.rr (under M) i) := by
  let L := PresheafOfModules.free.{0} R.obj
  let α := 𝟙 R.obj
  let S := PresheafOfModules.sheafification (R := R) α
  let adj := (PresheafOfModules.freeAdjunction.{0} R.obj).comp
    (PresheafOfModules.sheafificationAdjunction (R := R) α)
  let a := yoneda.map (homOfLE i)
  have hm : Mono (L.map a) := by
    apply PresheafOfModules.mono_of_injective
    intro X
    exact Finsupp.mapDomain_injective (M := ↥(R.obj.obj X))
      (f := a.app X) (fun x y _ => Subsingleton.elim (α := X.unop ⟶ V) x y)
  have hm' : Mono (S.map (L.map a)) := inferInstance
  intro t
  let f : yoneda.obj V ⟶ ((under M).obj ⋙ forget AddCommGrpCat) := yonedaEquiv.symm t
  let g : S.obj (L.obj (yoneda.obj V)) ⟶ M := (adj.homEquiv _ M).symm f
  let b := Injective.factorThru g (S.map (L.map a))
  refine ⟨yonedaEquiv (adj.homEquiv _ M b),?_⟩
  have h := adj.homEquiv_naturality_left a b
  rw [show (PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (R := R) α).map a ≫ b = g from Injective.comp_factorThru g (S.map (L.map a)),
    show adj.homEquiv _ M g = f from (adj.homEquiv _ M).apply_symm_apply _] at h
  exact (yonedaEquiv_naturality (adj.homEquiv _ M b) (homOfLE i)).trans
    ((congrArg yonedaEquiv h.symm).trans
      ((yonedaEquiv (F := ((under M).obj ⋙ forget AddCommGrpCat)) (X := V)).apply_symm_apply t))

theorem flasque (M : SheafOfModules.{0} R) [Injective M] :
    TopCat.Sheaf.IsFlasque (under M) where
  epi {_ _} i := (AddCommGrpCat.epi_iff_surjective _).mpr (module_surj M i.unop.le)

theorem under_exact {C : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) :
    (C.map (SheafOfModules.toSheaf R)).ShortExact := by
  let F := SheafOfModules.toSheaf.{0} R
  have hm := h.mono_f
  refine ShortComplex.ShortExact.mk'
    (h.exact.map_of_mono_of_preservesKernel F hm inferInstance)
    (inferInstanceAs (Mono (F.map C.f))) ?_
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hx
  obtain ⟨W,i,hw,t,ht⟩ := epi_lifts C.g h.epi_g U s x hx
  exact ⟨W,i,⟨t,ht⟩,hw⟩

end Oka.Grauert
