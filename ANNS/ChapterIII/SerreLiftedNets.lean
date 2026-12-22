module

public import ANNS.ChapterIII.SerreLiftNets

/-! # ANNS III.2.132. Successive corrections through the open map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4900
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]

variable (π : E →+ F) (s : Surjective π) (o : IsOpenMap π)
    {U : ℕ → Set E} (u : (𝓝 (0 : E)).HasAntitoneBasis U)
    (add : ∀ n, U (n+1) + U (n+1) ⊆ U n)

omit [IsUniformAddGroup E] in
include s o u add in
theorem lifted_nets {K : Set F} (h : TotallyBounded K) :
    ∃ b : ℕ → K → E, (∀ n, (range (b n)).Finite) ∧
      (∀ n x, b (n+1) x - b n x ∈ U (n+1)) ∧
      (∀ n x, x.val - π (b n x) ∈ π '' U n) := by
  classical
  have hV (n : ℕ) : π '' U (n + 2) ∈ 𝓝 (0 : F) := by
    simpa only [map_zero] using o.image_mem_nhds (u.mem (n+2))
  choose a ha d using fun n => finite_approx h (hV n)
  choose t e f using fun n => choose_small π s (U (n+1))
  let b : ℕ → K → E := Nat.rec (fun x => t 0 (a 0 x))
    (fun n g x => g x + t n (a (n+1) x - a n x))
  have b0 (x : K) : b 0 x = t 0 (a 0 x) := rfl
  have step (n : ℕ) (x : K) : b (n+1) x = b n x + t n (a (n+1) x - a n x) := rfl
  have proj (n : ℕ) (x : K) : π (b n x) = a n x := by
    induction n with
    | zero => rw [b0,e]
    | succ n ih => rw [step,map_add,ih,e]; abel
  refine ⟨b,?_,?_,?_⟩
  · intro n
    induction n with
    | zero =>
      refine ((ha 0).image (t 0)).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨_,mem_range_self x,(b0 x).symm⟩
    | succ n ih =>
      refine (ih.image2 (fun y z => y + t n z) ((ha (n+1)).image2 (· - ·) (ha n))).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨_,mem_range_self x,_,⟨_,mem_range_self x,_,mem_range_self x,rfl⟩,(step n x).symm⟩
  · intro n x
    rw [step,add_sub_cancel_left]
    apply f
    obtain ⟨v,hv,ev⟩ := (d (n+1) x).2
    obtain ⟨w,hw,ew⟩ := (d n x).1
    refine ⟨v+w,add (n+1) ⟨v,u.antitone (by omega) hv,w,hw,rfl⟩,?_⟩
    rw [map_add,ev,ew,sub_add_sub_cancel]
  · intro n x
    rw [proj]
    exact image_mono (u.antitone (by omega : n ≤ n+2)) (d n x).1

end ANNS.ChapterIII.SupportDuality

