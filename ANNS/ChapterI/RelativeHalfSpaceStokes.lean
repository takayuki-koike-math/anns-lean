module

public import ANNS.ChapterI.ManifoldCompactCutoff
public import ANNS.ChapterI.LocalHalfSpaceStokes

/-! # Half-space Stokes with support controlled only along the half-space

Away from the compact carrier inside the closed half-space, the integrand
vanishes locally. Its behavior on the rest of the open parameter domain is
irrelevant. A smooth cutoff removes that part before applying Stokes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.BoxFormStokes

variable {n : ℕ}

theorem relative_halfSpace_stokes (i : Fin (n+1)) (η : Model n → Form n)
    {U K : Set (Model n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hη : ContDiffOn ℝ ∞ η U)
    (hs : ∀ x ∈ U ∩ halfSpace i,x ∉ K → η =ᶠ[𝓝 x] 0) :
    (∫ x in U ∩ halfSpace i,extDeriv η x (frame n))=
      -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},faceCoefficient n i (η (i.insertNth 0 y))) := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
  let a := ManifoldOpenPartitions.compactCutoff (E := Model n)
    (⟨interior L,isOpen_interior⟩ : Opens (Model n)) (⟨K,hK⟩ : Compacts (Model n)) hKL
  let ζ := fun y ↦ a.weight y • η y
  have hζ : ContDiffOn ℝ ∞ ζ U :=
    (contMDiff_iff_contDiff.mp a.smooth).contDiffOn.smul hη
  have hz : ∀ x ∈ U,x ∉ L → ζ x=0 := by
    intro x _ hx
    have ha : a.weight x=0 := (a.zero_away x (fun h ↦ hx (interior_subset h))).eq_of_nhds
    ext v
    simp [ζ,ha]
  have he : ∀ x ∈ U ∩ halfSpace i,ζ =ᶠ[𝓝 x] η := by
    intro x hx
    by_cases h : x ∈ K
    · filter_upwards [a.one_near x h] with y hy
      simp [ζ,show a.weight y=1 from hy]
    · filter_upwards [hs x hx h] with y hy
      ext v
      simp [ζ,show η y=0 from hy]
  calc
    _=∫ x in U ∩ halfSpace i,extDeriv ζ x (frame n) := by
      apply setIntegral_congr_fun (hU.measurableSet.inter (measurableSet_halfSpace i))
      exact fun x hx ↦ congrArg (fun b ↦ b (frame n)) (he x hx).extDeriv_eq.symm
    _= -(∫ y in {y : Fin n → ℝ | i.insertNth 0 y ∈ U},faceCoefficient n i (ζ (i.insertNth 0 y))) :=
      local_halfSpace_stokes i ζ hU hL hLU hζ hz
    _=_ := by
      congr 1
      apply setIntegral_congr_fun (hU.measurableSet.preimage
        (faceMap_smooth n i 0).continuous.measurable)
      intro y hy
      have h : i.insertNth 0 y ∈ halfSpace i := by
        change 0 ≤ i.insertNth (α := fun _ ↦ ℝ) 0 y i
        rw [Fin.insertNth_apply_same]
      exact congrArg (faceCoefficient n i) (he _ ⟨hy,h⟩).eq_of_nhds

end ANNS.BoxFormStokes
