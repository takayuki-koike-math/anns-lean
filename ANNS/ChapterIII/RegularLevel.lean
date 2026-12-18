module

public import ANNS.ChapterIII.SubmersionForm
public import ANNS.ChapterIII.RegularSheetPoint

/-! # ANNS III.2.52. A centered system of coordinates for an independent part of a Jacobian -/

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

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Slice Atlas


/-- Local normal form, retaining the original linear combinations as the last coordinates. -/
structure Level (p : D) (f : H n → H r) (d : ℕ) where
  e : OpenPartialHomeomorph (H n) (H (d+r))
  mem : p.val ∈ e.source
  inside : e.source ⊆ D
  zero : e p.val = 0
  hol : AnalyticOnNhd ℂ e e.source
  inv : AnalyticOnNhd ℂ e.symm e.target
  eq : ∀ z, last d r (e z) = f z

def zeros (D : Opens (H n)) (f : H n → H r) : Set D := {q | f q.val = 0}

theorem level {f : H n → H r} (hf : AnalyticAt ℂ f p.val)
    (hs : Function.Surjective (fderiv ℂ f p.val)) (hz : f p.val = 0) (hd : n = d+r) :
    Nonempty (Level p f d) := by
  obtain ⟨k,hk,φ,hp,hD,h0,hu,hv,hl⟩ := submersion_form hf hs hz
    (D.isOpen.mem_nhds p.property)
  have e : k = d := by omega
  subst k
  exact ⟨φ,hp,hD,h0,hu,hv,hl⟩

namespace Level

variable {f : H n → H r} (a : Level p f d)

def point : zeros D f :=
  ⟨p,by change f p.val = 0; rw [← a.eq,a.zero,map_zero]⟩

def frame : Frame (domain D) a.point d r where
  e := (subchart D p).e.trans a.e
  admitted := ((domain D).admits_chart p).post a.hol a.inv
  mem := ⟨mem_subchart D p p,a.mem⟩
  zero := a.zero
  locus x _ := iff_of_eq (congrArg (· = 0) (a.eq x.val).symm)

theorem ambient_iff {z : H n} (hz : z ∈ a.e.source) :
    z ∈ Euclidean.ambient (zeros D f) ↔ last d r (a.e z) = 0 := by
  rw [a.eq]
  exact ⟨fun ⟨w,hw,he⟩ ↦ he ▸ (show f w.val = 0 from hw),
    fun h ↦ ⟨⟨z,a.inside hz⟩,h,rfl⟩⟩

end Level

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
