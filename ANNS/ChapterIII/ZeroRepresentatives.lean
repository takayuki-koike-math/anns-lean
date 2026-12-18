module

public import ANNS.ChapterIII.GermZeroLocus
public import ANNS.ChapterIII.SpaceLocalRings

/-! # ANNS III.2.37. Independence of the common zero germ from chosen generators and representatives -/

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

theorem generators (hR : LocallyNoetherian R) (I : Ideal (LocalRing R x)) (hx : x ∈ U) :
    ∃ (V : Opens R.space) (_ : V ≤ U) (hv : x ∈ V) (m : ℕ)
      (s : Fin m → Sections R.space V), generatedAt (R := R) s hv = I := by
  let := hR x
  obtain ⟨n,a,ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  obtain ⟨V,v,hv,b,hb⟩ := coefficient_representatives (R := structureSheaf R) hx
    (fun i ↦ forgetStalk R x (a i))
  have he : (fun i ↦ germAt R hv (b i)) = a := funext fun i ↦
    (forgetStalk R x).injective ((forgetStalk_germ hv _).trans (hb i))
  refine ⟨V,v,hv,n,b,?_⟩
  rw [generatedAt,he]
  exact ha

theorem zeros_antitone (hR : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (t : Fin k → Sections R.space V) (hu : x ∈ U) (hv : x ∈ V) :
    generatedAt (R := R) t hv ≤ (generatedAt (R := R) s hu).radical ↔
    ∀ᶠ y in 𝓝 x, y ∈ ZeroSet (R := R) s → y ∈ ZeroSet (R := R) t := by
  rw [← formula_157 hR s hu]
  constructor
  · intro h
    have e (i : Fin k) := (vanishing_germ hv (t i)).mp
      (show germAt R hv (t i) ∈ (vanishing R (ZeroSet (R := R) s)).atPoint x from
        h (Ideal.subset_span (Set.mem_range_self i)))
    filter_upwards [V.isOpen.mem_nhds hv,eventually_all.mpr e] with y hy he hys
    exact ⟨hy,fun i ↦ he i hy hys⟩
  intro h
  exact (vanish_equations t hv).trans (vanishing_le h)

theorem independent (hR : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (t : Fin k → Sections R.space V) (hu : x ∈ U) (hv : x ∈ V)
    (h : generatedAt (R := R) s hu = generatedAt (R := R) t hv) :
    ZeroSet (R := R) s =ᶠ[𝓝 x] ZeroSet (R := R) t := by
  filter_upwards [(zeros_antitone hR s t hu hv).mp (h.ge.trans Ideal.le_radical),
    (zeros_antitone hR t s hv hu).mp (h.le.trans Ideal.le_radical)] with y h₁ h₂
  exact ⟨h₁,h₂⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
