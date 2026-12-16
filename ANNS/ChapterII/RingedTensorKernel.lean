module

public import ANNS.ChapterII.RingedLocalExact

/-! # II.3.105. Local exactness and kernels after sheafification -/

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


variable (S : ShortComplex (pre X))

def LocalInj : Prop :=
  ∀ (T : Opens X) (a b : ev S.X₁ T), S.f.app (op T) a = S.f.app (op T) b →
    ∀ (p : X), p ∈ T → ∃ (D : Opens X) (k : D ≤ T), rest k a = rest k b ∧ p ∈ D

def LocalLift : Prop :=
  ∀ (T : Opens X) (a : ev S.X₂ T), S.g.app (op T) a = 0 →
    ∀ (p : X), p ∈ T → ∃ (D : Opens X) (k : D ≤ T) (b : ev S.X₁ D),
      S.f.app (op D) b = rest k a ∧ p ∈ D

theorem eval_injective (f : A ⟶ B) [Mono f] (T : Opens X) :
    Function.Injective (f.app (op T)) :=
  (ModuleCat.mono_iff_injective ((evaluation X T).map f)).mp inferInstance

theorem local_kernel (hinj : LocalInj S) (hlift : LocalLift S) :
    Local (kernel.lift S.g S.f S.zero) := by
  let m := kernel.lift S.g S.f S.zero
  let i := kernel.ι S.g
  have hm : ∀ (T : Opens X) (a : ev S.X₁ T),
      i.app (op T) (m.app (op T) a) = S.f.app (op T) a := fun T a ↦
    congrArg (fun f : S.X₁ ⟶ S.X₂ ↦ f.app (op T) a) (kernel.lift_ι S.g S.f S.zero)
  apply (GrothendieckTopology.W_iff_isLocallyBijective _ _).mpr
  constructor
  · constructor
    intro V x y e p h
    have he := (hm V.unop x).symm.trans ((congrArg (i.app V) e).trans (hm V.unop y))
    obtain ⟨D,k,hk,hp⟩ := hinj V.unop x y he p h
    exact ⟨D,homOfLE k,hk,hp⟩
  · constructor
    intro V x p h
    have he : S.g.app (op V) (i.app (op V) x) = 0 :=
      congrArg (fun f : kernel S.g ⟶ S.X₃ ↦ f.app (op V) x) (kernel.condition S.g)
    obtain ⟨D,k,y,hy,hp⟩ := hlift V _ he p h
    refine ⟨D,homOfLE k,⟨y,?_⟩,hp⟩
    apply eval_injective i D
    exact (hm D y).trans (hy.trans (natural i k x).symm)

theorem exact_sheafify (hinj : LocalInj S) (hlift : LocalLift S) :
    (S.map (sheafify X)).Exact ∧ Mono (S.map (sheafify X)).f := by
  let F := sheafify X
  let m := kernel.lift S.g S.f S.zero
  have : IsIso (F.map m) := iso_of_local _ (local_kernel S hinj hlift)
  constructor
  · rw [ShortComplex.exact_iff_epi_kernel_lift]
    have h : F.map m ≫ kernelComparison S.g F =
        kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero := by
      apply (cancel_mono (kernel.ι (F.map S.g))).mp
      unfold m
      rw [Category.assoc,kernelComparison_comp_ι,← F.map_comp,kernel.lift_ι,kernel.lift_ι]
    change Epi (kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero)
    rw [← h]
    infer_instance
  · change Mono (F.map S.f)
    rw [← kernel.lift_ι S.g S.f S.zero,F.map_comp]
    infer_instance


end Twist
end Descent
end ANNS.ChapterII.Ringed
