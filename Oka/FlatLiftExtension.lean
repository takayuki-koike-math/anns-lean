module

public import Oka.FlatLiftDual

/-! A linear functional vanishing on one adic neighbourhood extends along an injective map, with finite loss of order by Artin–Rees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open TensorProduct
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
variable [Module K V] [Module K W]

theorem factor (f : V →ₗ[K] W) (u : V →ₗ[K] K) (h : f.ker ≤ u.ker) :
    ∃ l : W →ₗ[K] K, ∀ x, l (f x) = u x := by
  let v := f.ker.liftQ u h
  let a := v.comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l,hl⟩ := a.exists_extend
  refine ⟨l,fun x => ?_⟩
  change l (f.range.subtype (f.rangeRestrict x)) = u x
  rw [← LinearMap.comp_apply,hl]
  change v (f.quotKerEquivRange.symm (f.quotKerEquivRange (f.ker.mkQ x))) = u x
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable [Module S V] [Module S W] [IsScalarTower K S V] [IsScalarTower K S W]

theorem continuous_extension [IsNoetherianRing S] [Module.Finite S W]
    (I : Ideal S) (f : V →ₗ[S] W) (h : Function.Injective f)
    (u : V →ₗ[K] K) (n : ℕ)
    (a : ∀ x ∈ I ^ n • (⊤ : Submodule S V), u x = 0) :
    ∃ m ≥ n, ∃ l : W →ₗ[K] K, (∀ x, l (f x) = u x) ∧
      ∀ y ∈ I ^ m • (⊤ : Submodule S W), l y = 0 := by
  obtain ⟨k,hk⟩ := FormalComparison.correction I f
  let L := I ^ (k+n) • (⊤ : Submodule S W)
  let j := L.mkQ.restrictScalars K
  have e : (j.comp (f.restrictScalars K)).ker ≤ u.ker := by
    intro x hx
    have hx' : f x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hx
    obtain ⟨y,hy,he⟩ := hk k le_rfl n x hx'
    rw [(map_eq_zero_iff _ h).mp hy,sub_zero] at he
    exact a x he
  obtain ⟨v,hv⟩ := factor _ _ e
  refine ⟨k+n,Nat.le_add_left _ _,v.comp j,hv,fun y hy => ?_⟩
  have z : j y = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hy
  rw [LinearMap.comp_apply,z,map_zero]
end Oka.Grauert.FlatLift
