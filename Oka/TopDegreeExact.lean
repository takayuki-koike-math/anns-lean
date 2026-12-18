module

public import Oka.FibreDimensionDirect
public import Oka.AnalyticSpaceTensorSupport
public import Oka.AnalyticSpaceProjectionUniversal

/-! Right exactness of the top higher direct image on coherent modules with prescribed support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open Horseshoe
attribute [local instance] Projection.image_additive

def Upper (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) : Prop :=
  ∀ y : Y, Adic.Upper f.lift q y (moduleSupport M)

theorem upper (h : ProperSupport f.base M) (m : Coherent X.R M)
    (b : ∀ y : Y, AnalyticDimension.Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    Upper f M q :=
  fun y _ i c => FibreDimension.above_dimension h m y (b y) i c (Nat.lt_succ_self q)

theorem epi (t : Upper f M q) (e : L ⟶ P) [Epi e] (s : moduleSupport L ⊆ moduleSupport M)
    (l : Coherent X.R L) (p : Coherent X.R P) : Epi ((image f q).map e) :=
  (FormalLifts.stalk_epi Y.scalars _).mpr fun y =>
    Adic.top_surjective f.lift q Y.scalars y (t y) e s l p

theorem right_exact (t : Upper f M q) (C : ShortComplex (SheafOfModules.{0} X.R))
    (e : C.Exact) [Epi C.g] (s : moduleSupport C.X₁ ⊆ moduleSupport M)
    (l : Coherent X.R C.X₁) (m : Coherent X.R C.X₂) (p : Coherent X.R C.X₃) :
    (C.map (image f q)).Exact := by
  let u := kernel.lift C.g C.f C.zero
  have : Epi u := (ShortComplex.exact_iff_epi_kernel_lift C).mp e
  have hu := epi t u s l (kernel_coherent _ m p)
  let D := ShortComplex.mk (kernel.ι C.g) C.g (kernel.condition C.g)
  have hd : D.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel C.g)
    (inferInstanceAs (Mono (kernel.ι C.g))) (inferInstanceAs (Epi C.g))
  have a : (D.map (image f q)).Exact := ((longExact (direct f.lift.σ) hd).middle q).exact
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  let i := kernel.lift (D.map (image f q)).g (D.map (image f q)).f (D.map (image f q)).zero
  have hi : Epi i := (ShortComplex.exact_iff_epi_kernel_lift _).mp a
  have he : kernel.lift (C.map (image f q)).g (C.map (image f q)).f (C.map (image f q)).zero =
      (image f q).map u ≫ i := by
    apply (cancel_mono (kernel.ι ((image f q).map C.g))).mp
    change _ ≫ kernel.ι (C.map (image f q)).g = _ ≫ kernel.ι (D.map (image f q)).g
    unfold i
    rw [kernel.lift_ι,Category.assoc,kernel.lift_ι]
    change (image f q).map C.f = (image f q).map u ≫ (image f q).map (kernel.ι C.g)
    unfold u
    rw [← Functor.map_comp,kernel.lift_ι]
  rw [he]
  infer_instance
end Oka.Grauert.AnalyticSpace.TopDegree
