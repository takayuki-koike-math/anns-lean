module

public import Oka.HyperSpectralPropagation
public import Oka.CohomologyDoubleEuler

/-! Euler calculations for an integer-valued additive invariant on a stable class of objects. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 141000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}

structure AdditiveInvariant (P : D → Prop) (w : D → ℤ) : Prop extends Stable P where
  iso : ∀ {A B : D}, (A ≅ B) → w A = w B
  vanishes : ∀ {A : D}, IsZero A → w A = 0
  add : ∀ {S : ShortComplex D}, S.ShortExact → P S.X₁ → P S.X₃ → w S.X₂ = w S.X₁ + w S.X₃

namespace AdditiveInvariant
variable (u : AdditiveInvariant P w)
include u

theorem image (g : A ⟶ B) (a : P A) (b : P B) : P (Abelian.image g) :=
  u.kernel _ b (u.cokernel g a b)

theorem cokernel_add (g : A ⟶ B) [Mono g] (a : P A) (b : P B) :
    w B = w A + w (cokernel g) := by
  let T := ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
  have e : T.ShortExact :=
    .mk' (T.exact_of_g_is_cokernel (cokernelIsCokernel g)) (by dsimp [T]; infer_instance)
      (by dsimp [T]; infer_instance)
  exact u.add e a (u.cokernel g a b)

theorem image_add (g : A ⟶ B) (a : P A) (b : P B) :
    w A = w (kernel g) + w (Abelian.image g) := by
  rw [← u.iso (Abelian.coimageIsoImage g)]
  exact u.cokernel_add (kernel.ι g) (u.kernel g a b) a

theorem homology_add (T : ShortComplex D) (a : P T.X₁) (b : P T.X₂) (c : P T.X₃) :
    w T.X₂ = w T.homology + w (Abelian.image T.f) + w (Abelian.image T.g) := by
  let d := kernel.ι T.g ≫ cokernel.π T.f
  have s : Abelian.image T.f ≅ kernel d :=
    IsLimit.conePointUniqueUpToIso T.abelianImageToKernelIsKernel (limit.isLimit _)
  have e : T.homology ≅ Abelian.coimage d :=
    (ShortComplex.LeftHomologyData.ofAbelian T).homologyIso
  rw [u.image_add T.g b c,u.iso s,u.iso e,add_comm (w (Abelian.coimage d))]
  exact congrArg (· + w (Abelian.image T.g)) (u.cokernel_add (kernel.ι d)
    (u.of_iso s.symm (u.image T.f a b)) (u.kernel T.g b c))
end AdditiveInvariant
end Oka.Grauert.Hyper.Numeric
