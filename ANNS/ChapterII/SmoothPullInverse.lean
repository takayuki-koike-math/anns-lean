module

public import ANNS.ChapterII.SmoothPullParallel
public import ANNS.ChapterII.CechBaseGerms
public import ANNS.ChapterII.GoodParallelLeray

/-! # ANNS II.3.65, II.3.73, II.3.83. The inverse image of the sheaf of parallel sections is the new coefficient sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Pull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {f : N ⟶ M} (P : FlatMaps.Along c d f)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


variable {U : Opens M} {V : Opens N} (i : V ≤ pre f U)

theorem parallel_restrict (s : Parallel.sectionGroup c hc A U) :
    (show Parallel.sectionGroup d hd D V from
      restrictSec f (parallel P hc hd A D hf) i s).val =
      P.pull hc hd A D hf (U := U) (V := V) (fun _ h ↦ i h) 0 s.val := by
  change Open.restriction D V (pre f U) i
    (show Parallel.sectionGroup d hd D (pre f U) from
      (parallel P hc hd A D hf).hom.app (op U) s).val = _
  rw [parallel_apply]
  exact (P.pull_restrict hc hd A D hf (U := U) (V := pre f U)
    (fun _ h ↦ h) (fun _ h ↦ i h) le_rfl i s.val).trans
      (congrArg (P.pull hc hd A D hf (U := U) (V := V) (fun _ h ↦ i h) 0)
        (Open.restriction_refl A U s.val))

theorem parallel_bijective [ContractibleSpace U] [ContractibleSpace V] :
    Function.Bijective (restrictSec f (parallel P hc hd A D hf) i) := by
  let a := NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square c hc A U)
  let b := NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square d hd D V)
  let g := P.induced hc hd A D hf (U := U) (V := V) (fun _ h ↦ i h) 0
  have h : Function.Bijective g :=
    P.on_contractible hc hd A D hf (U := U) (V := V) (fun _ h ↦ i h) 0
  have e : ⇑(restrictSec f (parallel P hc hd A D hf) i) = b ∘ g ∘ a.symm := by
    funext s
    exact Subtype.ext (parallel_restrict P hc hd A D hf i s)
  rw [e]
  exact b.bijective.comp (h.comp a.symm.bijective)

open TopCat.Presheaf

theorem adjoint_isIso : IsIso (adjoint f (parallel P hc hd A D hf)) := by
  let t := parallel P hc hd A D hf
  have : ∀ y : N, IsIso ((stalkFunctor AddCommGrpCat.{0} y).map (adjoint f t).hom) := by
    intro y
    obtain ⟨V₁,h₁,_,b₁⟩ := shrink E ⊤ (f y) trivial
    obtain ⟨V₂,h₂,j,b₂⟩ := shrink F (pre f V₁) y h₁
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      (adjoint_bijective f t y j h₂ ?_ ?_ (parallel_bijective P hc hd A D hf j))
    · exact rigid_germ _ _ h₁ (fun W ↦ shrink E W _)
        (Parallel.flat_rigid c hc A V₁)
    · exact rigid_germ _ _ h₂ (fun W ↦ shrink F W _)
        (Parallel.flat_rigid d hd D V₂)
  exact isIso_of_stalkFunctor_map_iso (adjoint f t)

def inverseImage : (inv f).obj (Parallel.sheaf c hc A) ≅ Parallel.sheaf d hd D :=
  have := adjoint_isIso P hc hd A D hf
  asIso (adjoint f (parallel P hc hd A D hf))

theorem inverseImage_germ (y : N) (hy : y ∈ V) (s : Parallel.sectionGroup c hc A U) :
    (stalkFunctor AddCommGrpCat.{0} y).map (inverseImage P hc hd A D hf).hom.hom
        ((stalkUnit f (Parallel.sheaf c hc A) y).hom
          (germ (Parallel.sheaf c hc A).obj U (f y) (i hy) s)) =
      germ (Parallel.sheaf d hd D).obj V y hy (restrictSec f (parallel P hc hd A D hf) i s) :=
  adjoint_germ f (parallel P hc hd A D hf) y i hy s

end ANNS.ChapterII.LocalDeRham.Pull
