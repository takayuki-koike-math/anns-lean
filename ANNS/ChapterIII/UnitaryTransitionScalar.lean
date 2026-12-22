module

public import ANNS.ChapterIII.CircleToPicard
public import ANNS.ChapterIII.UnitaryFlatNilpotents
public import ANNS.ChapterII.RankDescentLine

/-! # ANNS III.2.130. Rank-one unitary changes of frame are exactly the image of the circle sheaf on every open -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} {O : ι → Opens R.space} {c : Comparison.A (loc R) O 1}
    {b : Comparison.A (hol R) O 0}

open SpaceBundle RankDescent
variable {M N : Modules.Mod R.space.toRingedSpace}

theorem scalar_piece (s : Phase R U) (p : U) : ∃ (V : Opens R.space) (_ : p.val ∈ V)
    (k : V ≤ U) (z : ℂ), ‖z‖ = 1 ∧
      R.space.presheaf.map (homOfLE k).op (scalar R s) = Flat.constant R V z := by
  have h := (constant_iff _).mpr (phase_const s)
  rw [example_3_54_sections] at h
  obtain ⟨V,hv,i,he⟩ := h p
  refine ⟨V,hv,i.le,phase R s p,phase_norm s p,?_⟩
  rw [← scalar_res]
  apply scalar_ext (scalar_germ _)
  intro x
  have eq : phase R ((loc R).obj.map (homOfLE i.le).op s) x = phase R s p := he x ⟨p,hv⟩
  rw [eq]
  exact germAt_res le_top x.property (R.scalar _)

theorem unitary_scalar (g : Mat R 1 U) :
    Flat.OnOverlap R g ↔ ∃ s : Phase R U, g.val 0 0 = scalar R s := by
  constructor
  · intro hg
    let f := Flat.value (X := R) g
    have h (p : U) : ‖f p 0 0‖ = 1 :=
      Hypersurface.unitary_one (⟨f p,Flat.value_unitary hg p⟩)
    let e (p : U) : Circle := ⟨f p 0 0,mem_sphere_zero_iff_norm.mpr (h p)⟩
    have he : IsLocallyConstant (fun p : U ↦ Additive.ofMul (e p)) := by
      let v : Matrix (Fin 1) (Fin 1) ℂ → Additive Circle := fun m ↦
        if hm : ‖m 0 0‖ = 1 then Additive.ofMul ⟨m 0 0,mem_sphere_zero_iff_norm.mpr hm⟩ else 0
      have hh : (fun p : U ↦ Additive.ofMul (e p)) = v ∘ f := by ext1 p; simp [v,h,e]
      rw [hh]
      exact (Flat.locally_constant hg).comp v
    let t : Phase R U := ⟨_,he⟩
    exact ⟨t,scalar_ext (f := phase R t) (fun x ↦ SpaceBundle.Flat.germ_eq_constant hg x 0 0)
      (scalar_germ t)⟩
  · rintro ⟨s,hs⟩
    apply (Flat.line_iff g).mpr
    intro p
    obtain ⟨V,hv,k,z,hz,h⟩ := scalar_piece s p
    refine ⟨V,hv,k,z,hz,?_⟩
    change R.space.presheaf.map (homOfLE k).op (g.val 0 0) = _
    rw [hs,h]

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
