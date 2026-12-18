module

public import Oka.AnalyticSpaceTensorNatural
public import Oka.TraceReductionExact

/-! Tensor products preserve epimorphisms and right exact pairs of arbitrary analytic modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

theorem map_epi (f : M ⟶ M') (g : N ⟶ N') [Epi f] [Epi g] : Epi (map f g) := by
  apply (FormalLifts.stalk_epi X.scalars _).mpr
  intro x z
  obtain ⟨w,rfl⟩ := (stalkEquiv M' N' x).surjective z
  have h : Function.Surjective (mapAt f g x) := by
    let _ := ring X.T x
    let _ := structureAt X.scalars M x
    let _ := structureAt X.scalars N x
    let _ := structureAt X.scalars M' x
    let _ := structureAt X.scalars N' x
    exact TensorProduct.map_surjective (g := homAt f x) (g' := homAt g x)
      (onto X.scalars x f) (onto X.scalars x g)
  obtain ⟨v,rfl⟩ := h w
  exact ⟨_,natural f g x v⟩

theorem homAt_id (M : SheafOfModules.{0} X.R) (x : X) :
    let _ := structureAt X.scalars M x
    homAt (𝟙 M) x = LinearMap.id := by
  let _ := structureAt X.scalars M x
  apply LinearMap.ext
  intro z
  obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr z (show x ∈ (⊤ : Opens X) from trivial)
  exact morph_germ X.scalars (𝟙 M) h s

theorem map_zero_left (f : M ⟶ M') : map f (0 : N ⟶ N') = 0 := by
  apply Tensor.ext
  intro U s t
  rw [map_pair]
  change pair (action f U s) (0 : Sec N' U) = 0
  have h := pair_add (action f U s) (0 : Sec N' U) 0
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem map_zero_right (g : N ⟶ N') : map (0 : M ⟶ M') g = 0 := by
  apply Tensor.ext
  intro U s t
  rw [map_pair]
  change pair (0 : Sec M' U) (action g U t) = 0
  have h := add_pair (0 : Sec M' U) 0 (action g U t)
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

variable (P) (C : ShortComplex (SheafOfModules.{0} X.R))

def row : ShortComplex (SheafOfModules.{0} X.R) :=
  ShortComplex.mk (map (𝟙 P) C.f) (map (𝟙 P) C.g) (by rw [map_comp,C.zero,map_zero_left])

theorem row_exact (h : C.Exact) [Epi C.g] : (row P C).Exact := by
  apply TraceReduction.exact_of_stalk X.scalars
  intro x
  have e : Function.Exact (mapAt (𝟙 P) C.f x) (mapAt (𝟙 P) C.g x) := by
    let _ := ring X.T x
    let _ := structureAt X.scalars P x
    let _ := structureAt X.scalars C.X₁ x
    let _ := structureAt X.scalars C.X₂ x
    let _ := structureAt X.scalars C.X₃ x
    have hl := lTensor_exact (f := homAt C.f x) (g := homAt C.g x) (G X.scalars P x)
      (ComplexStalk.exact X.scalars x h) (onto X.scalars x C.g)
    unfold mapAt
    rw [homAt_id]
    exact hl
  intro y
  change G X.scalars (obj P C.X₂) x at y
  obtain ⟨z,rfl⟩ := (stalkEquiv P C.X₂ x).surjective y
  constructor
  · intro t
    change morph X.scalars x (map (𝟙 P) C.g) _ = 0 at t
    rw [natural, map_eq_zero_iff _ (stalkEquiv P C.X₃ x).injective] at t
    obtain ⟨a,rfl⟩ := (e _).mp t
    exact ⟨_,natural _ _ _ a⟩
  · rintro ⟨w,hw⟩
    rw [← hw]
    exact zero_morph X.scalars (row P C).zero w

theorem row_epi [Epi C.g] : Epi (row P C).g := map_epi (𝟙 P) C.g
end Tensor
end Oka.Grauert.AnalyticSpace
