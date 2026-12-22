module

public import ANNS.ChapterIII.ManifoldIdentity
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterIII.AtlasSheaf

/-! # ANNS III.2.192. Relative compactness of components and extension from infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter Set Function
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {Ω W U : Opens X}
    {x y : X} {K C S : Set X} {f g : X → ℂ}

def AtInfinity (A : Atlas X) (Ω : Opens X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ Ω → ∀ f : X → ℂ, (∀ x ∈ (Ω : Set X) \ K, A.Good f x) →
    ∃ g : X → ℂ, (∀ x ∈ Ω, A.Good g x) ∧
      ∃ C : Set X, IsCompact C ∧ C ⊆ Ω ∧ EqOn f g ((Ω : Set X) \ C)

def NoCompactComponent (Ω : Opens X) (K : Set X) : Prop :=
  ∀ x ∈ (Ω : Set X) \ K, ¬IsCompact (closure
    ((Subtype.val : ↥Ω → X) ⁻¹' connectedComponentIn ((Ω : Set X) \ K) x))

variable [T2Space X]

theorem components_iff :
    NoCompactComponent Ω K ↔ ∀ x ∈ (Ω : Set X) \ K, ∀ C : Set X, IsCompact C → C ⊆ Ω →
      ∃ y ∈ connectedComponentIn ((Ω : Set X) \ K) x, y ∉ C := by
  constructor
  · intro h x hx C k i
    by_contra! w
    apply h x hx
    have l : IsCompact ((Subtype.val : ↥Ω → X) ⁻¹' C) := by
      apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
    exact l.closure_of_subset fun y hy => w y hy
  intro h x hx l
  obtain ⟨y,hy,e⟩ := h x hx _ (l.image continuous_subtypeVal)
    (by rintro _ ⟨z,_,rfl⟩;exact z.property)
  exact e ⟨⟨y,(connectedComponentIn_subset _ _ hy).1⟩,subset_closure hy,rfl⟩

theorem propagate (k : IsCompact K) (nc : NoCompactComponent Ω K)
    (hf : ∀ y ∈ (Ω : Set X) \ K, A.Good f y) (hg : ∀ y ∈ Ω, A.Good g y)
    (l : IsCompact C) (i : C ⊆ Ω) (e : EqOn f g ((Ω : Set X) \ C)) :
    EqOn f g ((Ω : Set X) \ K) := by
  let _ := A.locally_path_connected
  intro x hx
  let W : Opens X := ⟨connectedComponentIn ((Ω : Set X) \ K) x,
    (Ω.isOpen.sdiff k.isClosed).connectedComponentIn⟩
  have sub : (W : Set X) ⊆ (Ω : Set X) \ K := connectedComponentIn_subset _ _
  obtain ⟨y,hy,ny⟩ := components_iff.mp nc x hx C l i
  have q : f =ᶠ[𝓝 y] g := by
    filter_upwards [(Ω.isOpen.sdiff l.isClosed).mem_nhds
      (show y ∈ (Ω : Set X) \ C from ⟨(sub hy).1,ny⟩)] with _ h using e h
  exact Cartan.Boundary.Concavity.identity (A:=A) (W:=W)
    (fun z hz => hf z (sub hz)) (fun z hz => hg z (sub hz).1)
    isPreconnected_connectedComponentIn hy q (mem_connectedComponentIn hx)

end ANNS.ChapterIII.Ohsawa.Hartogs

