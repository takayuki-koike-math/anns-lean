module

public import ANNS.ChapterIII.AnalyticSingleton
public import ANNS.ChapterIII.ParameterNumber
public import ANNS.ChapterIII.SpaceDimension

/-! # ANNS III.2.40. Isolated common zeros characterize systems of parameters -/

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

namespace Dimension

open Branches
open scoped ENat

def Isolated (R : LocRingSpC) (x : R.space) {U : Opens R.space} (s : Fin m → Sections R.space U) : Prop :=
  ZeroSet (R := R) s =ᶠ[𝓝 x] ({x} : Set R.space)

theorem isolated_iff (s : Fin m → Sections R.space U) (hx : x ∈ U) :
    Isolated R x s ↔ ∃ (V : Opens R.space) (j : V ≤ U), x ∈ V ∧
      ZeroSet (R := R) (shrinkTuple j s) = {x} := by
  constructor
  · intro h
    obtain ⟨D,hd,ho,hxD⟩ := mem_nhds_iff.mp
      ((U.isOpen.eventually_mem hx).and (show ∀ᶠ y in 𝓝 x, _ from h))
    let V : Opens R.space := ⟨D,ho⟩
    have j : V ≤ U := fun _ hy ↦ (hd hy).1
    refine ⟨V,j,hxD,?_⟩
    rw [zeroSet_shrink]
    ext y
    exact ⟨fun ⟨h1,h2⟩ ↦ (hd h2).2.mp h1,by rintro rfl; exact ⟨(hd hxD).2.mpr rfl,hxD⟩⟩
  rintro ⟨V,j,hv,e⟩
  rw [zeroSet_shrink] at e
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  rw [← e,Set.mem_inter_iff]
  exact (and_iff_left hy).symm

theorem isolated_radical (h : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (hx : x ∈ U) :
    Isolated R x s ↔
      (generatedAt (R := R) s hx).radical = IsLocalRing.maximalIdeal (LocalRing R x) := by
  rw [Isolated,← setGerm_eq,← point_ideal,← formula_157 h s hx,← germIdeal_eq]
  exact ⟨congrArg (germIdeal R x),eq_of_ideals h ⟨U,hx,m,s,rfl⟩ (singleton_germ h x)⟩

theorem isolated_bound (h : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (hx : x ∈ U) (hi : Isolated R x s) : localDim R x ≤ m := by
  have := h.noetherian x
  exact parameters_bound _ ((isolated_radical h s hx).mp hi)

theorem isolated_exists (h : IsComplexSpace R) (hx : x ∈ U) :
    ∃ (n : ℕ), localDim R x = n ∧ ∃ V : Opens R.space, V ≤ U ∧ x ∈ V ∧
      ∃ s : Fin n → Sections R.space V, ZeroSet (R := R) s = {x} := by
  have := h.noetherian x
  obtain ⟨n,a,ha,e⟩ := parameters_exist (LocalRing R x)
  obtain ⟨V,v,hv,b,hb⟩ := coefficient_representatives (R := structureSheaf R) hx
    (fun i ↦ forgetStalk R x (a i))
  have he : (fun i ↦ germAt R hv (b i)) = a := funext fun i ↦
    (forgetStalk R x).injective ((forgetStalk_germ hv _).trans (hb i))
  have hi : Isolated R x b := (isolated_radical h b hv).mpr (by rw [generatedAt,he,ha])
  obtain ⟨W,j,hw,he'⟩ := (isolated_iff b hv).mp hi
  exact ⟨n,e,W,j.trans v,hw,shrinkTuple j b,he'⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
