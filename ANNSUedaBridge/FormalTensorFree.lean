module

public import ANNSUedaBridge.FormalTensorMatrix

/-! # ANNS IV.2.19. Powers on a free module and on a finite span -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Completed.Division
open Tower ModuleTower
variable {A : Type} [CommRing A] {I : Ideal A} {m n : ℕ}
    {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]

variable {I₀ K T : Type} [Fintype I₀] [Fintype K] [Fintype T]

theorem range_linMap (s : K → M) :
    LinearMap.range (linMap (A:=A) s) = Submodule.span A (Set.range s) := by
  ext v
  exact (Submodule.mem_span_range_iff_exists_fun _).symm

theorem map_part (f : M →ₗ[A] N) :
    (part I M n).map f = I ^ (n+1) • (LinearMap.range f) := by
  rw [part,Submodule.map_smul'',Submodule.map_top]

theorem mem_part (a : I₀ → A) :
    a ∈ part I (I₀ → A) n ↔ ∀ i, a i ∈ I ^ (n+1) := by
  constructor
  · intro ha i
    have e : a i ∈ (part I (I₀ → A) n).map (LinearMap.proj i) := ⟨a,ha,rfl⟩
    rw [map_part] at e
    have c : a i ∈ I ^ (n+1) • (⊤ : Submodule A A) :=
      (smul_mono_right _ le_top : I ^ (n+1) • (LinearMap.proj (R:=A)
        (φ := fun _ : I₀ => A) i).range ≤ I ^ (n+1) • (⊤ : Submodule A A)) e
    rwa [Tower.top_power] at c
  · intro h
    have d (i : I₀) : a i • (Pi.single i (1 : A) : I₀ → A) ∈ part I (I₀ → A) n :=
      Submodule.smul_mem_smul (h i) Submodule.mem_top
    have e : ∑ i, a i • (Pi.single i (1 : A) : I₀ → A) = a := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
    exact e ▸ Submodule.sum_mem (part I (I₀ → A) n) (fun i _ => d i)

abbrev unitCols (A I₀ : Type) [CommRing A] (i : I₀) : I₀ → A := Pi.single i 1

theorem basis_span (A I₀ : Type) [CommRing A] [Fintype I₀] :
    Submodule.span A (Set.range (unitCols A I₀)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨v,?_⟩
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unitCols]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

theorem span_part (s : K → M) (z : M) :
    z ∈ I ^ (n+1) • Submodule.span A (Set.range s) ↔
      ∃ a : K → A, (∀ k, a k ∈ I ^ (n+1)) ∧ linMap s a = z := by
  rw [← range_linMap,← map_part]
  exact exists_congr fun a => and_congr (mem_part a) Iff.rfl

omit [Fintype K] [Fintype T] in
theorem span_sum (s : K → M) (t : T → M) :
    Submodule.span A (Set.range (Sum.elim s t)) =
      Submodule.span A (Set.range s) ⊔ Submodule.span A (Set.range t) := by
  rw [← Submodule.span_union]
  apply congrArg (Submodule.span A)
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl (Set.mem_range_self i)
    | inr i => exact Or.inr (Set.mem_range_self i)
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

end FormalPrinciple.Change.FormalSpace.Completed.Division
end
end ANNS.ChapterIV.JetTopology
