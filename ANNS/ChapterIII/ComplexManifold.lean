module

public import ANNS.ChapterIII.ChartEmbedding
public import ANNS.ChapterIII.AtlasIsomorphisms

/-! # ANNS III.2.1, (138). Complex manifolds as locally ringed spaces over ℂ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

abbrev model (V : Opens (H n)) : LocRingSpC := (domain V).object

def ModeledAt (R : LocRingSpC) (x : R.space) (n : ℕ) : Prop :=
  ∃ (U : Opens R.space) (V : Opens (H n)), x ∈ U ∧ Nonempty (R.restrict U ≅ model V)

def Modeled (R : LocRingSpC) : Prop := ∀ x : R.space, ∃ n : ℕ, ModeledAt R x n

/-- ANNS v1.2, Definition III.2.1. No bound on the dimensions of different components. -/
structure IsComplexManifold (R : LocRingSpC) : Prop where
  hausdorff : T2Space R.space
  countable : SecondCountableTopology R.space
  chart : Modeled R

theorem definition_2_1 (R : LocRingSpC) :
    IsComplexManifold R ↔ T2Space R.space ∧ SecondCountableTopology R.space ∧
      ∀ x : R.space, ∃ (n : ℕ) (U : Opens R.space) (V : Opens (H n)),
        x ∈ U ∧ Nonempty (R.restrict U ≅ model V) :=
  ⟨fun h ↦ ⟨h.hausdorff,h.countable,h.chart⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2⟩⟩

theorem Atlas.modeledAt (A : Atlas X) (p : X) :
    ModeledAt A.object p (A.chart p).dim :=
  ⟨_,_,A.mem p,ChartModel.chart_iso (A.admits_chart p)⟩

theorem Atlas.modeled (A : Atlas X) : Modeled A.object := fun x ↦ ⟨_,A.modeledAt x⟩

theorem Atlas.manifold [T2Space X] [SecondCountableTopology X] (A : Atlas X) :
    IsComplexManifold A.object :=
  ⟨inferInstanceAs (T2Space X),inferInstanceAs (SecondCountableTopology X),A.modeled⟩

theorem example_2_3_domain (V : Opens (H n)) : IsComplexManifold (model V) :=
  (domain V).manifold

theorem example_2_3_space (n : ℕ) : IsComplexManifold (plain n).object :=
  (plain n).manifold

structure Patch (R : LocRingSpC) (x : R.space) where
  dim : ℕ
  V : Opens (H dim)
  i : model V ⟶ R
  immersion : LocallyRingedSpace.IsOpenImmersion i.val
  center : V
  atCenter : i.val.base center = x

attribute [instance] Patch.immersion

def Patch.ofIso {U : Opens R.space} (hx : x ∈ U) {V : Opens (H n)}
    (e : R.restrict U ≅ model V) : Patch R x where
  dim := n
  V := V
  i := e.inv ≫ inclusion R U
  immersion := by
    change LocallyRingedSpace.IsOpenImmersion
      ((LocRingSpC.forget.mapIso e).inv ≫ R.space.ofRestrict U.isOpenEmbedding)
    infer_instance
  center := e.hom.val.base ⟨x,hx⟩
  atCenter := congrArg (fun f : R.restrict U ⟶ R.restrict U ↦
    (f.val.base ⟨x,hx⟩ : U).val) e.hom_inv_id

theorem ModeledAt.patch (h : ModeledAt R x n) : ∃ a : Patch R x, a.dim = n := by
  obtain ⟨_,_,hx,⟨e⟩⟩ := h
  exact ⟨Patch.ofIso hx e,rfl⟩

def Modeled.patches (h : Modeled R) (x : R.space) : Patch R x :=
  (h x).choose_spec.patch.choose

end ANNS.ChapterIII.ComplexGeometry
