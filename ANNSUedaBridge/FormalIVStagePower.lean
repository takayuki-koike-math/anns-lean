module

public import ANNSUedaBridge.FormalIVSupport
public import ANNSUedaBridge.FormalIVLower
public import ANNS.ChapterIII.VanishingImage

/-! # ANNS IV.2.14. The intrinsic ideal on a finite thickening and its powers -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

open JetStage

theorem finite_ideal (R : LocRingSpC) (n : ℕ) (p : (thick (ideal R) n).base) :
    ((ideal R).atPoint p.val).map ((thick (ideal R) n).germRestrict p) =
      (ideal (stage R n)).atPoint p := by
  let J := thick (ideal R) n
  have hi : Topology.IsEmbedding J.inclusionMap.val.base := IsEmbedding.subtypeVal
  have he : ∀ z, J.inclusionMap.val.base z ∈ (univ : Set R.space) ↔
      z ∈ (univ : Set J.object.space) := fun _ => Iff.rfl
  have hu : ∀ᶠ z in 𝓝 (J.inclusionMap.val.base p), z ∈ (univ : Set R.space) →
      z ∈ Set.range J.inclusionMap.val.base :=
    Eventually.of_forall fun z _ => ⟨place R n z,rfl⟩
  exact vanishing_map J.inclusionMap hi he p hu (J.germRestrict_surjective p)

theorem finite_power (R : LocRingSpC) {m n : ℕ} (e : m ≤ n)
    (p : (thick (ideal R) n).base) :
    (RingHom.ker (Tower.lower ((ideal R).atPoint p.val) e)).map (finiteStalk R n p).toRingHom =
      (ideal (stage R n)).atPoint p ^ (m+1) := by
  rw [lower_kernel,Ideal.map_map,Ideal.map_pow,← finite_ideal R n p]
  rfl

theorem finite_power_iff {m n : ℕ} (e : m ≤ n) (p : (thick (ideal R) n).base)
    (z : Tower.Jet ((ideal R).atPoint p.val) n) :
    finiteStalk R n p z ∈ (ideal (stage R n)).atPoint p ^ (m+1) ↔
      Tower.lower _ e z = 0 := by
  rw [← finite_power R e p]
  constructor
  · intro h
    obtain ⟨a,ha,t⟩ := (Ideal.mem_map_iff_of_surjective (finiteStalk R n p).toRingHom
      (finiteStalk R n p).surjective).mp h
    obtain rfl := (finiteStalk R n p).injective t
    exact ha
  · exact fun hz => Ideal.mem_map_of_mem (finiteStalk R n p).toRingHom hz

end Compact

end ANNS.ChapterIV.SteinLimit
