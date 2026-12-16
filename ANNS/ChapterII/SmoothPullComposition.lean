module

public import ANNS.ChapterII.SmoothPullInverse
public import ANNS.ChapterII.FlatTransportIdentity

/-! # ANNS II.3.65, II.3.73, II.3.83. The morphism on parallel sections is a functor for changes of the base. -/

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


def onOpen (U : Opens M) (s : Parallel.sectionGroup c hc A U) :
    Parallel.sectionGroup d hd D (pre f U) :=
  (parallel P hc hd A D hf).hom.app (op U) s

theorem onOpen_eval {U : Opens M} (s : Parallel.sectionGroup c hc A U)
    {y : N} (hy : y ∈ pre f U) (v : Fin 0 → TangentSpace 𝓘(ℝ,F) y) :
    (onOpen P hc hd A D hf U s).val.val y v =
      P.val y • (show Fin r → ℂ from s.val.val (f y) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y ∘ v)) := by
  unfold onOpen
  rw [parallel_apply]
  exact P.pull_eval hc hd A D hf (fun _ h ↦ h) s.val hy v

theorem parallel_id :
    parallel (f := 𝟙 M) (Change.identity hc) hc hc A A contMDiff_id =
      identity (Parallel.sheaf c hc A) := by
  ext U s
  apply Subtype.ext
  apply Open.ext A
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  have h := onOpen_eval (f := 𝟙 M) (Change.identity hc) hc hc A A contMDiff_id
    (U := U.unop) s (y := x) hx v
  refine h.trans ?_
  change (1 : B) • (show Fin r → ℂ from _ ) = _
  rw [one_smul]
  exact congrArg ((show Parallel.sectionGroup c hc A U.unop from s).val.val x)
    (Subsingleton.elim _ _)

variable {W : TopCat.{0}} {J' R : Type} {e : CousinData.Cocycle J' W B} {g : W ⟶ N}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] [ChartedSpace R W]
    [IsManifold 𝓘(ℝ,R) ∞ W] [T2Space W] [SigmaCompactSpace W] (Q : FlatMaps.Along d e g) (he : e.IsFlat)
    (L' : SmoothBundle.AdaptedCenters (E := R) (Fin r → ℂ) (e.NativeFiber (F := Fin r → ℂ) he))
    (hg : ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,F) ∞ g)

theorem parallel_comp :
    parallel (f := g ≫ f) (P.comp Q hg.continuous) hc he A L' (hf.comp hg) =
      compose f (parallel P hc hd A D hf) g (parallel Q hd he D L' hg) := by
  ext U s
  apply Subtype.ext
  apply Open.ext L'
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  let b : Parallel.sectionGroup c hc A U.unop := s
  change (onOpen (f := g ≫ f) (P.comp Q hg.continuous) hc he A L' (hf.comp hg) U.unop b).val.val x v =
    (onOpen Q hd he D L' hg _ (onOpen P hc hd A D hf _ b)).val.val x v
  rw [onOpen_eval _ _ _ _ _ _ b hx,
    onOpen_eval Q hd he D L' hg (onOpen P hc hd A D hf U.unop b) (y := x)
      (show x ∈ pre g (pre f U.unop) from hx),
    onOpen_eval P hc hd A D hf b (show g x ∈ pre f U.unop from hx)]
  change (Q.val x * P.val (g x)) • (show Fin r → ℂ from _) =
    Q.val x • (P.val (g x) • (show Fin r → ℂ from _))
  rw [mul_smul]
  exact congrArg (fun v' ↦ Q.val x • (P.val (g x) •
    (show Fin r → ℂ from b.val.val (f (g x)) v'))) (Subsingleton.elim _ _)

end ANNS.ChapterII.LocalDeRham.Pull
