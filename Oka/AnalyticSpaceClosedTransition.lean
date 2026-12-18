module

public import Oka.AnalyticSpaceClosedRadical

/-! Kernel and nilpotence order for the maps comparing two embedded analytic structures. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace ClosedIdeal
variable {F G : ClosedIdeal X} (e : F.ideal ≤ G.ideal)

theorem kernel_at (G : ClosedIdeal X) (z : G.space) {x : X} (p : G.inclusion.base z = x) :
    RingHom.ker (G.inclusion.atPoint z p) = G.ideal x := by
  subst x
  exact G.kernel z

theorem transition_kernel (z : G.space) :
    RingHom.ker ((transition e).stalkMap z) =
      Ideal.map (F.inclusion.stalkMap ((transition e).base z))
        (G.ideal (F.inclusion.base ((transition e).base z))) := by
  let t := transition e
  have p : G.inclusion.base z = F.inclusion.base (t.base z) :=
    (base_apply (transition_comp e) z).symm
  rw [← kernel_at G z p,← at_equal (transition_comp e) z rfl p,at_rfl]
  have k : RingHom.ker ((t ≫ F.inclusion).stalkMap z) =
      Ideal.comap (F.inclusion.stalkMap (t.base z)) (RingHom.ker (t.stalkMap z)) := by
    ext a
    exact (comp_stalk t F.inclusion z a).congr_left
  rw [k,Ideal.map_comap_of_surjective _ (F.immersion.onto _)]

theorem transition_power (z : G.space) (n : ℕ) :
    (RingHom.ker ((transition e).stalkMap z)) ^ n = ⊥ ↔
      (G.ideal (G.inclusion.base z)) ^ n ≤ F.ideal (G.inclusion.base z) := by
  rw [transition_kernel,← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,F.kernel]
  change (G.ideal ((transition e ≫ F.inclusion).base z)) ^ n ≤
    F.ideal ((transition e ≫ F.inclusion).base z) ↔ _
  rw [transition_comp]

theorem transition_nil (t : G.locus = F.locus) (z : G.space) :
    ∃ n : ℕ, ∀ᶠ w in 𝓝 z, (RingHom.ker ((transition e).stalkMap w)) ^ n = ⊥ := by
  obtain ⟨n,p⟩ := power_near G F t (G.inclusion.base z)
  exact ⟨n,((G.inclusion.base.hom.continuous.tendsto z).eventually p).mono fun w a =>
    (transition_power e w n).mpr a⟩
end ClosedIdeal
end Oka.Grauert.AnalyticSpace
