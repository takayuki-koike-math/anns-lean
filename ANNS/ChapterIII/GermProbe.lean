module

public import ANNS.ChapterIII.PointIdealPowers
public import ANNS.ChapterIII.SectionToGerm

/-! # ANNS III.2.70. Reading a germ on a holomorphic test map, including lifted arcs. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Atlas Oka ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {D W : Opens X}

/-- Data at zero suffice. No extension to a globally defined holomorphic map is required. -/
structure TestMap (M : Atlas X) (p : X) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  fn : V → X
  zero : fn 0 = p
  continuous : ContinuousAt fn 0
  good : ∀ f : X → ℂ, M.Good f p → AnalyticAt ℂ (f ∘ fn) 0

namespace TestMap

variable (a : TestMap M p V)

theorem near (hp : p ∈ D) : ∀ᶠ v in 𝓝 (0 : V), a.fn v ∈ D :=
  a.continuous.eventually (D.isOpen.eventually_mem (by rw [a.zero];exact hp))

theorem at_value (s : M.Ring D) {v : V} (hv : a.fn v ∈ D) :
    (Atlas.extend s ∘ a.fn) v = s.val ⟨a.fn v,hv⟩ := extend_eq s ⟨_,hv⟩

def readHom (hp : p ∈ D) : M.Ring D →+* HolGerm V where
  toFun s := HolGerm.ofFun _ (a.good _ (extend_good s hp))
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [a.near hp] with v hv
    exact a.at_value (0 : M.Ring D) hv
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [a.near hp] with v hv
    exact a.at_value (1 : M.Ring D) hv
  map_add' s t := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [a.near hp] with v hv
    exact (a.at_value (s+t) hv).trans (congrArg₂ (· + ·) (a.at_value s hv) (a.at_value t hv)).symm
  map_mul' s t := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [a.near hp] with v hv
    exact (a.at_value (s*t) hv).trans (congrArg₂ (· * ·) (a.at_value s hv) (a.at_value t hv)).symm

theorem compatible (i : W ⟶ D) (hp : p ∈ W) (s : M.Ring D) :
    a.readHom hp (M.object.space.presheaf.map i.op s) = a.readHom (i.le hp) s := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [a.near hp] with v hv
  exact (a.at_value (D := W) _ hv).trans (a.at_value s (i.le hv)).symm

def cocone : Cocone ((OpenNhds.inclusion (X := M.object.space.toTopCat) p).op ⋙
    M.object.space.presheaf) :=
  ⟨CommRingCat.of (HolGerm V),⟨fun U ↦ CommRingCat.ofHom (a.readHom U.unop.property),by
    intro U W i
    apply ConcreteCategory.hom_ext
    intro s
    exact a.compatible ((OpenNhds.inclusion _).map i.unop) W.unop.property s⟩⟩

def probe : LocalRing M.object p →+* HolGerm V := (colimit.desc _ a.cocone).hom

theorem probe_germ (hp : p ∈ D) (s : M.Ring D) :
    a.probe (germAt M.object hp s) = HolGerm.ofFun _ (a.good _ (extend_good s hp)) :=
  ConcreteCategory.congr_hom (colimit.ι_desc a.cocone (op ⟨D,hp⟩)) s

end TestMap

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
