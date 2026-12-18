module

public import Oka.ProperBaseFibreConnecting

/-! Injective embeddings and the two surjective connecting maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)

abbrev resolution : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)

omit [T2Space X] in
theorem resolution_exact : (resolution M).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Injective.ι M))
    (inferInstanceAs (Mono (Injective.ι M))) (inferInstanceAs (Epi (cokernel.π (Injective.ι M))))

variable {M}

def arrow (a : M ⟶ N) : resolution M ⟶ resolution N := by
  let b := Injective.factorThru (a ≫ Injective.ι N) (Injective.ι M)
  have he : a ≫ Injective.ι N = Injective.ι M ≫ b := (Injective.comp_factorThru _ _).symm
  refine ShortComplex.homMk a b (cokernel.map _ _ a b he) he ?_
  change b ≫ cokernel.π (Injective.ι N) = cokernel.π _ ≫ cokernel.map _ _ a b he
  simp

variable (M) (q : ℕ)

omit [T2Space X] in
theorem left_onto :
    Function.Surjective (boundary σ c p (resolution_exact M) q) := by
  let _ : Injective (resolution M).X₂ := inferInstanceAs (Injective (Injective.under M))
  exact boundary_onto σ c p (resolution_exact M) q

include h in
theorem right_onto :
    Function.Surjective (fibreBoundary f p (resolution_exact M) q) := by
  let _ : Injective (resolution M).X₂ := inferInstanceAs (Injective (Injective.under M))
  exact fibreBoundary_onto f p (resolution_exact M) q h.compact
end Oka.Grauert.ProperBase
