module

public import ANNS.ChapterI.NativeSignedHomologyRepresentatives

/-! # Actual product homology on native manifold opens

The equivalence comes from the actual projections and inclusions of the
native product complex. Their identities are proved before passing to
mathlib homology and to the existing concrete quotient spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

variable (U V : Opens M)

def pairFst : pairComplex c hc A U V ⟶ complex c hc A U :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.fst ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    rfl)

def pairSnd : pairComplex c hc A U V ⟶ complex c hc A V :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.snd ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    rfl)

def pairInl : complex c hc A U ⟶ pairComplex c hc A U V :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inl ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (d c hc A U p η,d c hc A V p 0)=(d c hc A U p η,0)
    rw [map_zero])

def pairInr : complex c hc A V ⟶ pairComplex c hc A U V :=
  CochainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inr ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (d c hc A U p 0,d c hc A V p η)=(0,d c hc A V p η)
    rw [map_zero])

theorem pair_inl_fst : pairInl c hc A U V ≫ pairFst c hc A U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inr_snd : pairInr c hc A U V ≫ pairSnd c hc A U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inl_snd : pairInl c hc A U V ≫ pairSnd c hc A U V=0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inr_fst : pairInr c hc A U V ≫ pairFst c hc A U V=0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_total : pairFst c hc A U V ≫ pairInl c hc A U V+
    pairSnd c hc A U V ≫ pairInr c hc A U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  change (η.1,0)+(0,η.2)=η
  exact Prod.ext (add_zero η.1) (zero_add η.2)

def pairHomologyEquiv (p : ℕ) : (pairComplex c hc A U V).homology p ≃ₗ[ℂ]
    ((complex c hc A U).homology p × (complex c hc A V).homology p) := by
  let a := (HomologicalComplex.homologyMap (pairFst c hc A U V) p).hom
  let b := (HomologicalComplex.homologyMap (pairSnd c hc A U V) p).hom
  let i := (HomologicalComplex.homologyMap (pairInl c hc A U V) p).hom
  let j := (HomologicalComplex.homologyMap (pairInr c hc A U V) p).hom
  have ai : a.comp i=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairInl c hc A U V) p ≫
      HomologicalComplex.homologyMap (pairFst c hc A U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,pair_inl_fst,HomologicalComplex.homologyMap_id]
    rfl
  have bj : b.comp j=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairInr c hc A U V) p ≫
      HomologicalComplex.homologyMap (pairSnd c hc A U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,pair_inr_snd,HomologicalComplex.homologyMap_id]
    rfl
  have aj : a.comp j=0 := by
    change (HomologicalComplex.homologyMap (pairInr c hc A U V) p ≫
      HomologicalComplex.homologyMap (pairFst c hc A U V) p).hom=0
    rw [← HomologicalComplex.homologyMap_comp,pair_inr_fst,HomologicalComplex.homologyMap_zero]
    rfl
  have bi : b.comp i=0 := by
    change (HomologicalComplex.homologyMap (pairInl c hc A U V) p ≫
      HomologicalComplex.homologyMap (pairSnd c hc A U V) p).hom=0
    rw [← HomologicalComplex.homologyMap_comp,pair_inl_snd,HomologicalComplex.homologyMap_zero]
    rfl
  have total : i.comp a+j.comp b=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairFst c hc A U V) p ≫
      HomologicalComplex.homologyMap (pairInl c hc A U V) p+
      HomologicalComplex.homologyMap (pairSnd c hc A U V) p ≫
      HomologicalComplex.homologyMap (pairInr c hc A U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add,pair_total,HomologicalComplex.homologyMap_id]
    rfl
  refine LinearEquiv.ofLinearMap (a.prod b) (i.coprod j) ?_ ?_
  · apply LinearMap.ext
    intro η
    change (a (i η.1+j η.2),b (i η.1+j η.2))=η
    simp only [map_add]
    change ((a.comp i) η.1+(a.comp j) η.2,(b.comp i) η.1+(b.comp j) η.2)=η
    rw [ai,aj,bi,bj]
    simp
  · exact total

def pairCohomologyEquiv (p : ℕ) : (pairComplex c hc A U V).homology p ≃ₗ[ℂ]
    (Cohomology c hc A U p × Cohomology c hc A V p) :=
  (pairHomologyEquiv c hc A U V p).trans
    ((homologyEquiv c hc A U p).prodCongr (homologyEquiv c hc A V p))

end ANNS.NativeOpenFlat
