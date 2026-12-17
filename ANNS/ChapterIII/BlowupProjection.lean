module

public import ANNS.ChapterIII.BlowupGluing

/-! # ANNS III.2.15. The projection and both open embeddings. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

theorem in_inner {z : c.space} : z ∈ c.inner.source ↔ c.proj z ∈ c.e.source := Iff.rfl

theorem in_outer {z : c.space} : z ∈ c.outer.source ↔ c.proj z ≠ p := Iff.rfl

theorem chart_proj (z : c.space) :
    beta (basis n) (c.inner z) = c.e (c.proj z) := c.beta_toLocal z

theorem proj_chart (w : Model n) :
    c.proj (c.inner.symm w) = c.e.symm (beta (basis n) w) := c.base_ofLocal w

theorem proj_outer (x : X) : c.proj (c.outer.symm x) = x := base_place _ _

theorem inner_hol {z : c.space} (hz : z ∈ c.inner.source) :
    c.atlas.RegularAt (modelAtlas n) c.inner z := c.cover.forward (i := true) hz

theorem inner_inv {w : Model n} (hw : w ∈ c.inner.target) :
    (modelAtlas n).RegularAt c.atlas c.inner.symm w := c.cover.backward (i := true) hw

theorem outside {z : c.space} (hz : c.proj z ≠ p) :
    c.atlas.RegularAt A c.proj z := c.cover.forward (i := false) hz

theorem lift_outside {x : X} (hx : x ≠ p) :
    A.RegularAt c.atlas c.outer.symm x := c.cover.backward (i := false) hx

theorem regular : c.atlas.Regular A c.proj := by
  intro z
  by_cases h : c.proj z = p
  · have hz : z ∈ c.inner.source := c.in_inner.mpr (h.symm ▸ c.mem)
    exact (c.cover.from_patch (i := true) hz).mpr
      (((c.inverse (c.inner.map_source hz)).comp (beta_hol (basis n) (c.inner z))).congr
        (Eventually.of_forall fun y ↦ (c.proj_chart y).symm))
  exact c.outside h

theorem onto : Function.Surjective c.proj :=
  fun x ↦ ⟨c.outer.symm x,c.proj_outer x⟩

def offCenter : Opens c.space := ⟨c.outer.source,c.outer.open_source⟩

def puncture (p : X) : Opens X := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩

def offIso : (c.atlas.openAtlas c.offCenter).Biholo (A.openAtlas (puncture p)) where
  e := c.outer.toHomeomorphSourceTarget.toEquiv
  hol z := (into_open (s := fun u : c.offCenter ↦ c.proj u.val) (fun _ ↦ rfl)).mpr
    ((c.regular _).comp ((open_embedding _ _).immersion.regular z))
  inv z := (into_open (s := fun u : puncture p ↦ c.outer.symm u.val) (fun _ ↦ rfl)).mpr
    ((c.lift_outside z.property).comp ((open_embedding _ _).immersion.regular z))

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
