module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.Flat

/-! # ANNS IV.2.15. Descent through the restriction to a singleton -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {S T K : Type*} [CommRing S] [CommRing T] [CommRing K]

/-- Test faithful flatness by evaluating the restriction further at the closed point.
The intermediate target T need not have been identified with the source stalk. -/
theorem faithful [IsLocalRing S] [IsLocalRing K]
    (f : S →+* T) (v : T →+* K) [IsLocalHom (v.comp f)] (h : f.Flat) :
    letI := f.toAlgebra
    Module.FaithfullyFlat S T := by
  let _ := f.toAlgebra
  change Module.FaithfullyFlat S T
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal S T).mpr ⟨h,?_⟩
  intro I hi ht
  have hle : I.map f ≤ (IsLocalRing.maximalIdeal K).comap v := by
    rw [Ideal.map_le_iff_le_comap,Ideal.comap_comap,IsLocalRing.maximalIdeal_comap]
    exact IsLocalRing.le_maximalIdeal hi
  rw [Ideal.smul_top_eq_map,Submodule.restrictScalars_eq_top_iff] at ht
  exact Ideal.comap_ne_top v (IsLocalRing.maximalIdeal.isMaximal K).ne_top
    (top_le_iff.mp (ht.ge.trans hle))

theorem descend [IsLocalRing S] [IsLocalRing K] [IsNoetherianRing T]
    (f : S →+* T) (v : T →+* K) [IsLocalHom (v.comp f)] (h : f.Flat) :
    IsNoetherianRing S := by
  let _ := f.toAlgebra
  have : Module.FaithfullyFlat S T := faithful f v h
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat
    (A := T) (M := S) inferInstance

end ANNS.ChapterIV.SteinLimit
