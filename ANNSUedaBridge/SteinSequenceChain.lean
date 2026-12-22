module

public import ANNSUedaBridge.SteinSequenceGerms
public import Mathlib.RingTheory.Noetherian.Defs

/-! # ANNS IV.2.13. A strict chain of ideals in Γ(K, O) and the two conclusions of the exercise -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.SteinSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry AnalyticGeometry Atlas

/-- The nth ideal has the first n isolated-point idempotents as generators. -/
def chain (n : ℕ) : Ideal sections := Ideal.span (e '' Set.Iio n)

theorem chain_mono : Monotone chain :=
  fun _ _ d => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio d))

theorem chain_zero (n : ℕ) : chain n ≤ RingHom.ker (value (pt n)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,value_e]
  exact ite_eq_right (fun he => (show m < n from hm).ne (pt_injective he.symm))

theorem e_new (n : ℕ) : e n ∈ chain (n+1) ∧ e n ∉ chain n := by
  refine ⟨Ideal.subset_span ⟨n,Nat.lt_succ_self n,rfl⟩,?_⟩
  intro h
  have v := RingHom.mem_ker.mp (chain_zero n h)
  rw [value_e,ite_eq_left rfl] at v
  exact one_ne_zero v

theorem strict : StrictMono chain := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_le_not_ge (chain_mono (Nat.le_succ _)) (fun h => (e_new n).2 (h (e_new n).1))

theorem non_noetherian : ¬ IsNoetherianRing sections := by
  intro h
  let f : ℕ →o Submodule sections sections := ⟨chain,chain_mono⟩
  obtain ⟨n,t⟩ := (monotone_stabilizes_iff_noetherian.mpr h) f
  exact (strict (Nat.lt_succ_self n)).ne (t _ (Nat.le_succ n))

theorem K_eq :
    K = {0} ∪ {z : ℂ | ∃ n : ℕ, 0 < n ∧ 1 / (n : ℂ) = z} := by
  ext z
  constructor
  · rintro (h|⟨i,rfl⟩)
    · exact Or.inl h
    exact Or.inr ⟨i+1,Nat.succ_pos _,by simp only [Nat.cast_add,Nat.cast_one,point]⟩
  rintro (h|⟨n,hn,rfl⟩)
  · exact Or.inl h
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n => exact Or.inr ⟨n,by rw [Nat.cast_succ];rfl⟩

/-- ANNS v1.2, p.613 and Appendix p.907. The compact set has a basis of Stein
opens but its ring of holomorphic germs is not Noetherian. -/
theorem mini_exercise_2_13 :
    IsCompact K ∧
    (∀ U : Set ℂ, IsOpen U → K ⊆ U →
      ∃ V : Opens ℂ, K ⊆ V ∧ (V : Set ℂ) ⊆ U ∧
        IsComplexSpace (plane V) ∧ SteinSpace (plane V)) ∧
    ¬ IsNoetherianRing (((TopCat.Sheaf.pullback CommRingCat.{0} incl).obj
      line.object.space.sheaf).obj.obj (op ⊤)) :=
  ⟨compact,basis,non_noetherian⟩

end
end ANNS.ChapterIV.SteinSequence
