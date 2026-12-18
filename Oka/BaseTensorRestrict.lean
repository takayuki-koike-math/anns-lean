module

public import Oka.FiniteLayerNilpotent
public import Oka.FiniteLayerRows
public import Oka.ChangeScalarsTest

/-! Restriction of coefficient modules and exact rows along a ring homomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {E E' M N : Type}
variable [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
open scoped TensorProduct

def res (E : Type) [AddCommGroup E] [Module S E] : ModuleCat.{0} R :=
  let _ := Module.compHom E φ
  ModuleCat.of R E

theorem smul (r : R) (y : E) :
    r • (show res φ E from y) = (show res φ E from φ r • y) := rfl

def map (l : E →ₗ[S] E') : res φ E →ₗ[R] res φ E' where
  toFun := l
  map_add' := map_add l
  map_smul' := fun r y => l.map_smul (φ r) y

theorem map_apply (l : E →ₗ[S] E') (y : E) :
    map φ l (show res φ E from y) = (show res φ E' from l y) := rfl

theorem exact (P : Submodule S E) :
    Function.Exact (map φ P.subtype) (map φ P.mkQ) :=
  LinearMap.exact_subtype_mkQ P

theorem length_add (P : Submodule S E) :
    Module.length R (res φ E) =
      Module.length R (res φ P) + Module.length R (res φ (E ⧸ P)) :=
  Module.length_eq_add_of_exact (map φ P.subtype) (map φ P.mkQ)
    P.subtype_injective P.mkQ_surjective (exact φ P)

theorem finite_extension (P : Submodule S E)
    (a : IsFiniteLength R (res φ P)) (b : IsFiniteLength R (res φ (E ⧸ P))) :
    IsFiniteLength R (res φ E) := by
  rw [← Module.length_ne_top_iff,length_add φ P]
  lift Module.length R (res φ P) to ℕ using Module.length_ne_top_iff.mpr a with i hi
  lift Module.length R (res φ (E ⧸ P)) to ℕ using Module.length_ne_top_iff.mpr b with j hj
  rw [← Nat.cast_add]
  exact ENat.natCast_ne_top _
end Oka.Grauert.BaseTensor
