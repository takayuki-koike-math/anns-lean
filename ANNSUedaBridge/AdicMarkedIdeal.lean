module

public import ANNSUedaBridge.AdicJetLength

/-! # ANNS IV.2.22–24. Extended ideal and intrinsic ideal under the same series coordinate -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace AnalyticLine
open FormalPrinciple.Change.Tower ANNS.HolomorphicGerm PowerSeries

theorem intrinsic : IsLocalRing.maximalIdeal Series = axis :=
  maximalIdeal_eq_span_X

theorem extended (c : ℂ) (k : ℕ) :
    (marked c k).map (taylor c) = axis ^ (k+1) := by
  rw [marked,vanishing,Ideal.map_pow,Ideal.map_span,Set.image_singleton,taylor_w]

def extendedIdeal (c : ℂ) (k : ℕ) : Ideal (Limit (marked c k)) :=
  (marked c k).map (of (marked c k))

theorem extended_completed (c : ℂ) (k : ℕ) :
    (extendedIdeal c k).map (completed c k).toRingHom = axis ^ (k+1) := by
  have h : (completed c k).toRingHom.comp (of (marked c k)) = taylor c :=
    RingHom.ext (completed_of c k)
  rw [extendedIdeal,Ideal.map_map,h,extended]

theorem reduced_extended (c : ℂ) (k : ℕ) :
    ((extendedIdeal c k).map (completed c k).toRingHom).radical =
      IsLocalRing.maximalIdeal Series := by
  rw [extended_completed,Ideal.radical_pow _ (Nat.succ_ne_zero k),intrinsic,
    axis_prime.radical]

def zeroth : Jet axis 0 ≃+* ℂ :=
  (Ideal.quotEquivOfEq (show axis ^ (0+1) = IsLocalRing.maximalIdeal Series by
    rw [pow_one,intrinsic])).trans PowerSeries.residueFieldOfPowerSeries

def reduced_zeroth (c : ℂ) : Jet (vanishing c) 0 ≃+* ℂ :=
  ((dense c).jetEquiv 0).trans zeroth

theorem different_stages (c : ℂ) (n : ℕ) :
    ¬ Nonempty (Jet (vanishing c ^ 2) n ≃+* Jet (vanishing c) n) := by
  rintro ⟨e⟩
  apply distinguish (n:=n) (m:=index 1 n) (by rw [index,one_mul];omega)
  exact ⟨((finite c 1 n).symm.trans e).trans ((dense c).jetEquiv n)⟩

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
