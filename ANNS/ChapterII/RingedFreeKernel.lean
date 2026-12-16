module

public import ANNS.ChapterII.RingedTensorSupport
public import ANNS.ChapterII.RingedExactProjection
public import ANNS.ChapterII.RingedTensorKernel

/-! # II.3.105. Local lifting of kernels for arbitrary local bases -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}


variable {E : Modules.Mod X}

abbrev value (X : RingedSpace.{u}) (T : Opens X) : Modules.Mod X ⥤ ModuleCat.{u} (R X T) :=
  SheafOfModules.evaluation (ring X) (op T)

theorem on_tensor (f : M ⟶ N) (T : Opens X) (a : ev (prod (base M) E) T) :
    ((before E).map f).app (op T) a = ((value X T).map f).hom.rTensor (sec E T) a := rfl

theorem before_zero (E : Modules.Mod X) : (before E).PreservesZeroMorphisms := by
  constructor
  intro M N
  ext T a
  rw [on_tensor]
  change (0 : sec M T.unop →ₗ[R X T.unop] sec N T.unop).rTensor (sec E T.unop) a = 0
  rw [LinearMap.rTensor_zero,LinearMap.zero_apply]

variable (S : ShortComplex (Modules.Mod X))

theorem on_sections (hs : S.ShortExact) (T : Opens X) :
    Function.Exact ((value X T).map S.f).hom ((value X T).map S.g).hom ∧
    Function.Injective ((value X T).map S.f).hom := by
  let G := value X T
  have : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation.{u} (ring X) (op T)))
  have hG : G.Additive := remark_3_39_left G
  have hx := G.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp this S hs
  exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hx.1,
    (ModuleCat.mono_iff_injective _).mp hx.2⟩

attribute [local instance] before_zero

theorem before_inj (hs : S.ShortExact) (h : Modules.LocallyFree E) :
    LocalInj (S.map (before E)) := by
  intro T x y he p hp
  obtain ⟨D,k,hd,B,hB,l,r,hr⟩ := split_near h S.X₁ (x-y) p hp
  have hh : ((before E).map S.f).app (op D) (rest k (x-y)) = 0 := by
    erw [natural,map_sub,he,sub_self]
    exact map_zero _
  have hz := fixed_inj _ (on_sections S hs D).2 _ hh l r hr
  exact ⟨D,k,sub_eq_zero.mp ((map_sub _ x y).symm.trans hz),hd⟩

theorem before_lift (hs : S.ShortExact) (h : Modules.LocallyFree E) :
    LocalLift (S.map (before E)) := by
  intro T x he p hp
  obtain ⟨D,k,hd,B,hB,l,r,hr⟩ := split_near h S.X₂ x p hp
  have hh : ((before E).map S.g).app (op D) (rest k x) = 0 := by
    erw [natural,he]
    exact map_zero _
  obtain ⟨b,hb⟩ := fixed_exact _ _ (on_sections S hs D).1 _ hh l r hr
  exact ⟨D,k,b,hb,hd⟩

theorem locally_free_flat (h : Modules.LocallyFree E) : Modules.Flat E := by
  apply (definition_3_38 _).mpr
  intro S hs
  have hh := exact_sheafify (S.map (before E)) (before_inj S hs h) (before_lift S hs h)
  have := hs.epi_g
  exact ⟨⟨((S.map (before E)).map (sheafify X)).zero,hh.1⟩,hh.2,tensor_epi E S.g⟩


end Twist
end Descent
end ANNS.ChapterII.Ringed
