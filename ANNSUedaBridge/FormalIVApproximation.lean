module

public import ANNSUedaBridge.FormalIVColumns
public import ANNSUedaBridge.FormalIVClosed

/-! # ANNS IV.2.14. Lifting and correcting a relation within a specified error -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R S P Q : Type*} [CommRing R] [CommRing S] [CommRing P] [CommRing Q]
variable {ι : Type*} [Fintype ι]

/-- Lift all the coefficients in an expression at one finite stage.
Only the equations for its columns need subsequent correction. -/
theorem lift_relation {f : R →+* S} (t : R →+* P) (q : S →+* Q) (g : P →+* Q)
    (ht : Surjective t) (hq : Surjective q) (comm : ∀ z, g (t z) = q (f z)) (flat : g.Flat)
    {a : ι → R} {x : ι → S} (h : row (f ∘ a) x = 0) :
    ∃ (k : ℕ) (v : Fin k → ι → R) (y : Fin k → S),
      (∀ j, row a (v j) ∈ RingHom.ker t) ∧
      ∀ i, x i - ∑ j, y j * f (v j i) ∈ RingHom.ker q := by
  have e : row (g ∘ t ∘ a) (q ∘ x) = 0 := by
    rw [show g ∘ t ∘ a = q ∘ f ∘ a from funext (fun i => comm (a i))]
    rw [← row_natural,h,map_zero]
  obtain ⟨k,c,b,hc,hb⟩ := flat_generates flat (a := t ∘ a) e
  choose v hv using fun j i => ht (c j i)
  choose y hy using fun j => hq (b j)
  refine ⟨k,v,y,fun j => ?_,fun i => ?_⟩
  · rw [RingHom.mem_ker,row_natural, show t ∘ v j = c j from funext (hv j)]
    exact hc j
  · rw [RingHom.mem_ker,map_sub,map_sum,sub_eq_zero]
    have u := congrFun hb i
    rw [Finset.sum_apply] at u
    refine u.trans (Finset.sum_congr rfl ?_)
    intro j _
    change b j * g (c j i) = _
    rw [map_mul,hy,← hv,comm]

/-- With correction available at a deeper stage we can make the error as small as J. -/
theorem approximate {f : R →+* S} (t : R →+* P) (q : S →+* Q) (g : P →+* Q)
    (ht : Surjective t) (hq : Surjective q) (comm : ∀ z, g (t z) = q (f z)) (flat : g.Flat)
    {a : ι → R} {x : ι → S} (h : row (f ∘ a) x = 0)
    (J : Ideal S) (small : RingHom.ker q ≤ J)
    (correct : ∀ z, row a z ∈ RingHom.ker t →
      ∃ w, row a w = 0 ∧ ∀ i, f (z i - w i) ∈ J) :
    ∃ z, Generated f a z ∧ x - z ∈ J • (⊤ : Submodule S (ι → S)) := by
  obtain ⟨k,v,y,hv,hy⟩ := lift_relation t q g ht hq comm flat h
  choose w hw he using fun j => correct (v j) (hv j)
  refine ⟨_,⟨k,w,y,hw,rfl⟩,(vector_mem _ _).mpr ?_⟩
  intro i
  have hs : (∑ j, y j * f (v j i)) - (∑ j, y j * f (w j i)) ∈ J := by
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [← mul_sub,← map_sub]
    exact J.mul_mem_left _ (he j i)
  have hit := J.add_mem (small (hy i)) hs
  rw [sub_add_sub_cancel] at hit
  rw [Pi.sub_apply,Finset.sum_apply]
  exact hit

end ANNS.ChapterIV.SteinLimit
