module

public import ANNS.ChapterII.RingedLocalExact
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # II.3.103–105. Every finite locally free sheaf is flat

An evaluation on a subopen preserves the finite product of copies of the unit.
This argument needs no uniform rank bound on the covering family.
-/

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

open SheafOfModules

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

def freeSections (q : LocalGeneratorsData.{u} M) [q.IsLocallyFreeData] (i : q.I)
    [Finite (q.generators i).I] (h : T ≤ q.X i) :
    sec M T ≃ₗ[R X T] ((q.generators i).I → R X T) := by
  let I := (q.generators i).I
  let E := SheafOfModules.evaluation.{u} ((ring X).over (q.X i)) (op (Over.mk (homOfLE h)))
  let F : I → SheafOfModules ((ring X).over (q.X i)) := fun _ ↦ unit _
  let j : M.over (q.X i) ≅ ∏ᶜ F :=
    localBasis q i ≪≫ (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
  let e := E.mapIso j ≪≫ PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi (fun i ↦ E.obj (F i))
  exact e.toLinearEquiv

theorem finite_locally_free_flat (h : FiniteLocallyFree M) : Modules.Flat M := by
  obtain ⟨q,hq,hf⟩ := h
  apply flat_of_flat_sections M ((Opens.coversTop_iff _ q.X).mp q.coversTop)
  intro i T k
  have := (hf.isFiniteType i).finite
  have : Module.Free (R X T) (sec M T) := Module.Free.of_equiv (freeSections q i k).symm
  infer_instance

theorem fixed_rank_flat {r : ℕ} (h : Rank M r) : Modules.Flat M :=
  finite_locally_free_flat h.finite

end Twist
end Descent
end ANNS.ChapterII.Ringed
