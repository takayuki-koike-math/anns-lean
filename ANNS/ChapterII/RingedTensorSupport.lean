module

public import ANNS.ChapterII.RingedTruncation

/-! # II.3.105. Finite support of tensor sections in a free chart -/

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

def cutTensor (M : Modules.Mod X) (s : Finset I) (h : T ≤ U) :
    ev (prod (base M) E) T →ₗ[R X T] ev (prod (base M) E) T :=
  (trim e s h).lTensor (sec M T)

theorem cut_res (M : Modules.Mod X) (s : Finset I) (h : T ≤ U) (k : D ≤ T)
    (a : ev (prod (base M) E) T) :
    cutTensor e M s (k.trans h) (rest k a) = rest k (cutTensor e M s h a) := by
  change sec M T ⊗[R X T] sec E T at a
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
      change resM k x ⊗ₜ[R X D] trim e s (k.trans h) (resM k y) =
        resM k x ⊗ₜ[R X D] resM k (trim e s h y)
      rw [trim_res]
  | add a b ha hb =>
      change cutTensor e M s _ (rest k (show ev (prod (base M) E) T from a+b)) = _
      erw [rest_add,map_add,ha,hb,map_add,rest_add]

theorem tensor_near (M : Modules.Mod X) (h : T ≤ U) (x : X) (hx : x ∈ T)
    (a : ev (prod (base M) E) T) :
    ∃ (D : Opens X) (k : D ≤ T), x ∈ D ∧ ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      cutTensor e M t (k.trans h) (rest k a) = rest k a := by
  change sec M T ⊗[R X T] sec E T at a
  induction a using TensorProduct.inductionOn with
  | tmul b c =>
      obtain ⟨D,k,hd,s,hs⟩ := trim_near e h x hx c
      exact ⟨D,k,hd,s,fun t ht ↦ congrArg (fun z ↦ resM k b ⊗ₜ[R X D] z) (hs t ht)⟩
  | add a b ha hb =>
      obtain ⟨Y,m,hy,s,hs⟩ := ha
      obtain ⟨Z,n,hz,r,hr⟩ := hb
      let k : Y ⊓ Z ≤ Y := inf_le_left
      let l : Y ⊓ Z ≤ Z := inf_le_right
      refine ⟨_,k.trans m,⟨hy,hz⟩,s ∪ r,?_⟩
      intro t ht
      have ea := (cut_res e M t (m.trans h) k (rest m a)).trans
        (congrArg (rest k) (hs t (Finset.union_subset_iff.mp ht).1))
      have eb := (cut_res e M t (n.trans h) l (rest n b)).trans
        (congrArg (rest l) (hr t (Finset.union_subset_iff.mp ht).2))
      rw [rest_rest] at ea eb
      erw [rest_add,map_add,ea,eb]

theorem split_near (h : Modules.LocallyFree E) (M : Modules.Mod X) 
    (a : ev (prod (base M) E) T) (p : X) (hp : p ∈ T) :
    ∃ (D : Opens X) (k : D ≤ T), p ∈ D ∧
    ∃ (B : ModuleCat.{u} (R X D)) (_ : Module.Flat (R X D) B)
      (l : sec E D →ₗ[R X D] B) (r : B →ₗ[R X D] sec E D),
      (r.comp l).lTensor (sec M D) (rest k a) = rest k a := by
  obtain ⟨q,hq⟩ := h
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show p ∈ iSup q.X by rw [H]; trivial)
  let W := T ⊓ q.X i
  let k : W ≤ T := inf_le_left
  obtain ⟨D,l,hd,s,hs⟩ :=
    tensor_near (localBasis q i) M (T := W) inf_le_right p ⟨hp,hi⟩ (rest k a)
  have ht := hs s le_rfl
  rw [rest_rest] at ht
  let u : D ≤ q.X i := l.trans inf_le_right
  let B : ModuleCat (R X D) := ModuleCat.of _ (partialSec s u)
  have : Module.Free (R X D) B := partial_free s u
  exact ⟨D,l.trans k,hd,B,inferInstance,take (localBasis q i) s u,put (localBasis q i) s u,ht⟩


end Twist
end Descent
end ANNS.ChapterII.Ringed
