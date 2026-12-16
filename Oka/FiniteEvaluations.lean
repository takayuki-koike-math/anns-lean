module

public import Oka.FibreRank

/-! A finite-dimensional space of functions admits an injective evaluation on exactly its dimension in points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {X V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {Z : Set X}


theorem sample_le (d : ℕ) (e : V →ₗ[ℂ] (Z → ℂ)) (he : Function.Injective e)
    (hd : Module.finrank ℂ V ≤ d) :
    ∃ E : Set X, E.Finite ∧ E ⊆ Z ∧ E.ncard ≤ Module.finrank ℂ V ∧
      ∀ v, (∀ x : Z, x.val ∈ E → e v x = 0) → v = 0 := by
  induction d generalizing V with
  | zero =>
    have hs := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨∅,finite_empty,empty_subset _,by simp,fun _ _ => hs.elim _ _⟩
  | succ d ih =>
    cases subsingleton_or_nontrivial V with
    | inl hs => exact ⟨∅,finite_empty,empty_subset _,by simp,fun _ _ => hs.elim _ _⟩
    | inr hn =>
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      obtain ⟨x,hx⟩ := Function.ne_iff.mp (show e v ≠ e 0 from he.ne hv)
      rw [map_zero,Pi.zero_apply] at hx
      let f := (LinearMap.proj x).comp e
      have hk : f.ker ≠ ⊤ := fun h => hx (LinearMap.mem_ker.mp (h.symm ▸ Submodule.mem_top))
      have hlt := Submodule.finrank_lt hk
      obtain ⟨E,hE,hZ,hs,hm⟩ := ih (e.comp f.ker.subtype)
        (he.comp Subtype.val_injective) (by omega)
      refine ⟨insert x.val E,hE.insert _,insert_subset x.property hZ,
        (ncard_insert_le _ _).trans (by omega),fun y hy => ?_⟩
      have h : y ∈ f.ker := hy x (mem_insert _ _)
      exact congrArg Subtype.val (hm ⟨y,h⟩ (fun z hz => hy z (mem_insert_of_mem _ hz)))

theorem sample (e : V →ₗ[ℂ] (Z → ℂ)) (he : Function.Injective e) :
    ∃ E : Set X, E.Finite ∧ E ⊆ Z ∧ E.ncard = Module.finrank ℂ V ∧
      ∀ v, (∀ x : Z, x.val ∈ E → e v x = 0) → v = 0 := by
  obtain ⟨E,hE,hZ,hs,hm⟩ := sample_le _ e he le_rfl
  let _ := hE.fintype
  let f : V →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun v x => e v ⟨x.val,hZ x.property⟩
      map_add' := fun v w => by ext x; simp
      map_smul' := fun a v => by ext x; simp }
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v h =>
    hm v (fun x hx => congrFun h ⟨x.val,hx⟩)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
  exact ⟨E,hE,hZ,le_antisymm hs h,hm⟩

theorem sample_more (e : V →ₗ[ℂ] (Z → ℂ)) (he : Function.Injective e) (hi : Z.Infinite) (k : ℕ) :
    ∃ E : Set X, E.Finite ∧ E ⊆ Z ∧ E.ncard = Module.finrank ℂ V + k ∧
      ∀ v, (∀ x : Z, x.val ∈ E → e v x = 0) → v = 0 := by
  obtain ⟨E,hE,hZ,hs,hm⟩ := sample e he
  obtain ⟨F,hF,hk⟩ := (hi.sdiff hE).exists_subset_card_eq k
  have hh : Disjoint E (F : Set X) := disjoint_left.mpr fun _ h f => (hF f).2 h
  exact ⟨E ∪ F,hE.union F.finite_toSet,union_subset hZ fun _ h => (hF h).1,
    by rw [ncard_union_eq hh hE F.finite_toSet,hs,ncard_coe_finset,hk],
    fun v h => hm v fun x hx => h x (Or.inl hx)⟩
end Oka.Grauert.SupportedFibres
