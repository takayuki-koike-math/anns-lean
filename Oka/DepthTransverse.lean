module

public import Oka.DepthSyzygy
public import Oka.DepthPrimeCut

/-! A kernel map stays injective modulo any prime whose codimension does not exceed the order of the syzygy. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}

theorem tensor_injective [Module.Flat R M] (f : M →ₗ[R] N)
    (j : V →ₗ[R] L) (u : Function.Injective j) (h : Function.Injective (f.lTensor L)) :
    Function.Injective (f.lTensor V) := by
  have e : (j.rTensor N).comp (f.lTensor V) = (f.lTensor L).comp (j.rTensor M) := by
    rw [LinearMap.rTensor_comp_lTensor,LinearMap.lTensor_comp_rTensor]
  have a : Function.Injective ((j.rTensor N).comp (f.lTensor V)) := by
    rw [e]
    exact h.comp (Module.Flat.rTensor_preserves_injective_linearMap j u)
  exact fun _ _ t => a (congrArg (j.rTensor N) t)

theorem prime_tensor [IsNoetherianRing R] [IsLocalRing R] [p.IsPrime] [Module.Flat R M]
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (t : RegularThrough R L k)
    (e : ringKrullDim (R ⧸ p) = d) (r : ringKrullDim R ≤ ((d+n : ℕ) : WithBot ℕ∞))
    (s : ((d+n : ℕ) : ℕ∞) ≤ value R R) (c : n ≤ k) :
    Function.Injective (f.lTensor (R ⧸ p)) := by
  obtain ⟨l,w,_,b,j,q⟩ := prime_cut e r s
  exact tensor_injective f j q (RegularSequence.residue_injective f u g v a
    (t l (w.le.trans c) b.toIsWeaklyRegular))
end Oka.Grauert.Depth
