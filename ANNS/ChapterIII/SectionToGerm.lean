module

public import ANNS.ChapterIII.ManifoldQuotients
public import ANNS.ChapterIII.DoublePointGerm
public import Oka.Germ

/-! # ANNS III.2.31. Passing from sections to the actual Oka germ at the origin -/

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

namespace EuclideanGerm

open Atlas Oka

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Atlas E}
    {D W : Opens E} (h : ∀ f : E → ℂ, A.Good f 0 ↔ AnalyticAt ℂ f 0)

omit [NormedSpace ℂ E] in
theorem extend_at (s : A.Ring D) {z : E} (hz : z ∈ D) : Atlas.extend s z = s.val ⟨z,hz⟩ :=
  extend_eq s ⟨z,hz⟩

def sectionHom (hp : (0:E) ∈ D) : A.Ring D →+* Oka.HolGerm E where
  toFun s := HolGerm.ofFun (Atlas.extend s) ((h _).mp (extend_good s hp))
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds hp] with z hz
    exact extend_at (A := A) (0 : A.Ring D) hz
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds hp] with z hz
    exact extend_at (A := A) (1 : A.Ring D) hz
  map_add' s t := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds hp] with z hz
    exact (extend_at (s+t) hz).trans (congrArg₂ (· + ·) (extend_at s hz) (extend_at t hz)).symm
  map_mul' s t := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds hp] with z hz
    exact (extend_at (s*t) hz).trans (congrArg₂ (· * ·) (extend_at s hz) (extend_at t hz)).symm

theorem compatible (i : W ⟶ D) (hp : (0:E) ∈ W) (s : A.Ring D) :
    sectionHom h hp (A.object.space.presheaf.map i.op s) = sectionHom h (i.le hp) s := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [W.isOpen.mem_nhds hp] with z hz
  exact (extend_at (A := A) (D := W) _ hz).trans (extend_at s (i.le hz)).symm

def cocone : Cocone ((OpenNhds.inclusion (X := A.object.space.toTopCat) (0:E)).op ⋙
      A.object.space.presheaf) :=
    ⟨CommRingCat.of (HolGerm E),⟨fun U ↦ CommRingCat.ofHom (sectionHom h U.unop.property),by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro s
      exact compatible h ((OpenNhds.inclusion _).map i.unop) V.unop.property s⟩⟩

def toGerm : LocalRing A.object (0:E) →+* HolGerm E := (colimit.desc _ (cocone h)).hom

theorem toGerm_germ (hp : (0:E) ∈ D) (s : A.Ring D) :
    toGerm h (A.object.space.presheaf.germ D (0:E) hp s) = sectionHom h hp s :=
  ConcreteCategory.congr_hom (colimit.ι_desc (cocone h) (op ⟨D,hp⟩)) s

theorem toGerm_fun (hp : (0:E) ∈ D) (s : A.Ring D) (f : E → ℂ)
    (hf : AnalyticAt ℂ f 0) (he : ∀ z : D, s.val z = f z.val) :
    toGerm h (A.object.space.presheaf.germ D (0:E) hp s) = HolGerm.ofFun f hf := by
  rw [toGerm_germ]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [D.isOpen.mem_nhds hp] with z hz
  exact (extend_at s hz).trans (he ⟨z,hz⟩)

end EuclideanGerm

end ANNS.ChapterIII.ComplexGeometry
