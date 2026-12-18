module

public import Oka.GrauertLocalSeparated
public import Oka.GrauertLocalPair

/-! Hausdorff neighbourhoods of the supported part of a fibre suffice. Points outside the support need not separate. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}

variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)

def SeparatedOnSupport (f : TopCat.of X ⟶ TopCat.of Y) (M : SheafOfModules.{0} R) : Prop :=
  ∀ p : Y, (moduleSupport M ∩ f ⁻¹' ({p} : Set Y)).Pairwise
    (fun x y => Disjoint (𝓝 x) (𝓝 y))

theorem separated_on_support (h : IsSeparatedMap f) : SeparatedOnSupport f M := by
  intro p x hx y hy d
  obtain ⟨V,W,i,j,v,w,e⟩ := h x y ((show f x = p from hx.2).trans
    (show f y = p from hy.2).symm) d
  exact Filter.disjoint_iff.mpr ⟨V,i.mem_nhds v,W,j.mem_nhds w,e⟩

theorem ProperSupport.on_hausdorff (h : ProperSupport f M) (V : Opens Y)
    [T2Space V] [LocallyCompactSpace V] :
    ProperSupport (part f V) (Open.restrict (pre f V) M) := by
  apply properSupport_iff.mpr
  intro K k
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [support_eq]
  convert h.compact (k.image continuous_subtypeVal) using 1
  ext x
  constructor
  · rintro ⟨z,⟨hz,hk⟩,rfl⟩
    exact ⟨hz,part f V z,hk,rfl⟩
  · rintro ⟨hx,z,hz,e⟩
    let t : pre f V := ⟨x,show f x ∈ V from e ▸ z.property⟩
    exact ⟨t,⟨hx,show part f V t ∈ K from
      (show z = part f V t from Subtype.ext e) ▸ hz⟩,rfl⟩

theorem ProperSupport.separated_pair (h : ProperSupport f M) (s : SeparatedOnSupport f M)
    (a : Atlas A) (b : Atlas B) (p : Y) (P : Opens Y) (hp : p ∈ P) :
    ∃ (V : Opens Y) (U : Opens (pre f V)), V ≤ P ∧ p ∈ V ∧ T2Space V ∧ T2Space U ∧
      moduleSupport (Open.restrict (pre f V) M) ⊆ U := by
  obtain ⟨K,i,t⟩ := a.hausdorff_near (h.compact (isCompact_singleton (x := p))) (s p)
  obtain ⟨W,w,j⟩ := h.neighbourhood (y := p) K fun x hx e => i ⟨hx,e⟩
  obtain ⟨V,l,v,k,_,_⟩ := b.small_stein p (P ⊓ W) ⟨hp,w⟩
  let U := down (pre f V) K
  let m : U → K := fun y => ⟨y.val.val,y.property⟩
  have e : Topology.IsEmbedding m := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change Topology.IsEmbedding ((Subtype.val : pre f V → X) ∘ (Subtype.val : U → pre f V))
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  refine ⟨V,U,l.trans inf_le_left,v,k,e.t2Space,?_⟩
  intro x hx
  exact j x.val (pre_le f (l.trans inf_le_right) x.property) (support_restrict _ _ hx)
end Oka.Grauert
