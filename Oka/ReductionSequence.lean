module

public import Oka.Thickening

/-! The short exact sequence of a module and its first reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


abbrev ab (M : SheafOfModules.{0} R) : AbSheaf X := (SheafOfModules.toSheaf R).obj M
abbrev row (M : SheafOfModules.{0} R) : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (D.inc M) (D.proj M) (cokernel.condition _)
abbrev seq (M : SheafOfModules.{0} R) := (D.row M).map (SheafOfModules.toSheaf R)

theorem row_exact (M : SheafOfModules.{0} R) : (D.row M).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (D.inc M))
    (inferInstanceAs (Mono (D.inc M))) (inferInstanceAs (Epi (D.proj M)))

theorem seq_exact (M : SheafOfModules.{0} R) : (D.seq M).ShortExact :=
  by
    let F := SheafOfModules.toSheaf.{0} R
    have hs := D.row_exact M
    have hm := hs.mono_f
    refine ShortComplex.ShortExact.mk'
      (hs.exact.map_of_mono_of_preservesKernel F hm inferInstance)
      (inferInstanceAs (Mono (F.map (D.row M).f))) ?_
    rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,TopCat.Presheaf.isLocallySurjective_iff]
    intro U s x hx
    obtain ⟨W,i,hw,t,ht⟩ := epi_lifts (D.row M).g hs.epi_g U s x hx
    exact ⟨W,i,⟨t,ht⟩,hw⟩

abbrev reduce (M : SheafOfModules.{0} R) (U : Opens X) := action (D.proj M) U

theorem reduce_res (i : W ≤ U) (s : Sec M U) :
    D.reduce M W (rst M i s) = rst (D.quotient M) i (D.reduce M U s) :=
  action_res (D.proj M) i s

theorem reduce_on (s : Sec M U) (h : D.member s) : D.reduce M U s = 0 := by
  exact congrArg (fun g : D.part M ⟶ D.quotient M => action g U ⟨s,h⟩)
    (cokernel.condition (D.inc M))

theorem ab_exact {S : ShortComplex (AbSheaf X)} (hS : S.ShortExact) (s : ASec S.X₂ U)
    (h : aa S.g U s = 0) : ∃ t : ASec S.X₁ U, aa S.f U t = s :=
  TopCat.Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f s h

theorem reduce_zero (s : Sec M U) (h : D.reduce M U s = 0) : D.member s := by
  obtain ⟨b,hb⟩ := ab_exact (U := U) (D.seq_exact M) s h
  have he : (b : Sec (D.part M) U).val = s := hb
  exact he ▸ (show D.member (b : Sec (D.part M) U).val from b.property)

theorem quotient_ann {b : Coeff R U} (h : D.map U b = 0) (s : Sec (D.quotient M) U) :
    b • s = 0 := by
  choose V i hv t ht using fun x : U =>
    epi_lifts (D.proj M) inferInstance U s x.val x.property
  apply rr_eq (ab (D.quotient M)) V i (fun x hx => ⟨⟨x,hx⟩,hv _⟩)
  intro x
  change rst _ _ (b • s) = rst _ _ 0
  rw [rst_zero,rst_smul,← ht,← map_smul]
  apply D.reduce_on
  intro y hy
  refine ⟨_,le_rfl,hy,?_⟩
  rw [rst_id]
  exact Submodule.subset_span ⟨_,by rw [D.map_res,h,map_zero],_,rfl⟩

end Oka.Stein.Thickening
