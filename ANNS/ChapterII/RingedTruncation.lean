module

public import ANNS.ChapterII.RingedLocalSupport

/-! # II.3.105. Finite projections in a free chart -/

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

open scoped Classical
open SheafOfModules
variable {I : Type u} {U : Opens X}


variable {E : Modules.Mod X} (e : E.over U ≅ localFree U I)


abbrev partialSec (s : Finset I) (h : T ≤ U) :=
  (localFree U s).val.obj (op (Over.mk (homOfLE h)))

def take (s : Finset I) (h : T ≤ U) :
    sec E T →ₗ[R X T] partialSec s h :=
  ((e.hom ≫ project U s).val.app (op (Over.mk (homOfLE h)))).hom

def put (s : Finset I) (h : T ≤ U) :
    partialSec s h →ₗ[R X T] sec E T :=
  ((includeFree U s ≫ e.inv).val.app (op (Over.mk (homOfLE h)))).hom

def trim (s : Finset I) (h : T ≤ U) : sec E T →ₗ[R X T] sec E T :=
  (put e s h).comp (take e s h)

theorem trim_res (s : Finset I) (h : T ≤ U) (k : D ≤ T) (x : sec E T) :
    trim e s (k.trans h) (resM k x) = resM k (trim e s h x) :=
  PresheafOfModules.naturality_apply (e.hom ≫ cut U s ≫ e.inv).val (Over.homMk
    (U := Over.mk (homOfLE (k.trans h))) (V := Over.mk (homOfLE h)) (homOfLE k)).op x

theorem trim_near (h : T ≤ U) (x : X) (hx : x ∈ T) (a : sec E T) :
    ∃ (D : Opens X) (k : D ≤ T), x ∈ D ∧ ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      trim e t (k.trans h) (resM k a) = resM k a := by
  let V := Over.mk (homOfLE h)
  obtain ⟨W,m,hw,s,hs⟩ := support_near V x hx (e.hom.val.app (op V) a)
  refine ⟨W.left,m.left.le,hw,s,?_⟩
  intro t ht
  let b := (E.over U).val.map m.op a
  have he : e.hom.val.app (op W) b =
      (localFree U I).val.map m.op (e.hom.val.app (op V) a) :=
    PresheafOfModules.naturality_apply e.hom.val m.op a
  have hf := hs t ht
  erw [← he] at hf
  exact (congrArg (e.inv.val.app (op W)) hf).trans
    (congrArg (fun g : E.over U ⟶ E.over U ↦ g.val.app (op W) b) e.hom_inv_id)

attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts

theorem partial_free (s : Finset I) (h : T ≤ U) :
    Module.Free (R X T) (partialSec s h) := by
  let G := SheafOfModules.evaluation.{u} (ringAt X U) (op (Over.mk (homOfLE h)))
  let F : s → SheafOfModules (ringAt X U) := fun _ ↦ unit _
  let j : localFree U s ≅ ∏ᶜ F := (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
  let l := G.mapIso j ≪≫ PreservesProduct.iso G F ≪≫ ModuleCat.piIsoPi (fun i ↦ G.obj (F i))
  let eq : partialSec s h ≃ₗ[R X T] (s → R X T) := l.toLinearEquiv
  exact Module.Free.of_equiv eq.symm

end Twist
end Descent
end ANNS.ChapterII.Ringed
