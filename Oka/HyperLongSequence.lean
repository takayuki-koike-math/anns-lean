module

public import Oka.HyperFiveTransport
public import Oka.HyperShortRow

/-! Splicing extensions of kernels by preceding cokernels into a single long exact sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {U B V : ℕ → D} (δ : ∀ p, V p ⟶ U (p+1))

structure LongSequence (U B V : ℕ → D) (δ : ∀ p, V p ⟶ U (p+1)) where
  first : ∀ p, U p ⟶ B p
  second : ∀ p, B p ⟶ V p
  mono : Mono (first 0)
  exact : ∀ p, (mk₄ (first p) (second p) (δ p) (first (p+1))).Exact

namespace LongSequence

def left : ℕ → D
  | 0 => U 0
  | p+1 => cokernel (δ p)

def quotient : ∀ p, U p ⟶ left δ p
  | 0 => 𝟙 _
  | p+1 => cokernel.π (δ p)

instance quotient_epi (p : ℕ) : Epi (quotient δ p) := by
  cases p with
  | zero => exact inferInstanceAs (Epi (𝟙 (U 0)))
  | succ p => exact inferInstanceAs (Epi (cokernel.π (δ p)))

def splice (h : ∀ p, ShortRow (left δ p) (B p) (kernel (δ p))) :
    LongSequence U B V δ where
  first p := quotient δ p ≫ (h p).f
  second p := (h p).g ≫ kernel.ι (δ p)
  mono := by
    have w : Mono (h 0).f := (h 0).exact.mono_f
    have : IsIso (quotient δ 0) := inferInstanceAs (IsIso (𝟙 (U 0)))
    infer_instance
  exact p := by
    have g : Epi (h p).g := (h p).exact.epi_g
    have f : Mono (h (p+1)).f := (h (p+1)).exact.mono_f
    apply exact_four
    · exact (factor_exact (h p).complex (h p).exact.exact
        (quotient δ p) (kernel.ι (δ p))).exact_toComposableArrows
    · simpa only [comp_id] using!
        (factor_exact _ (ShortComplex.exact_kernel (δ p)) (h p).g (𝟙 _)).exact_toComposableArrows
    · simpa only [id_comp] using!
        (@factor_exact D _ _ _ _ _ (ShortComplex.exact_cokernel (δ p))
          (𝟙 _) inferInstance (h (p+1)).f f).exact_toComposableArrows
end LongSequence
end Oka.Grauert.Hyper
