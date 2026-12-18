module

public import Oka.IntegralRatio

/-! Weak functions are the integral closure in the total quotient ring, also for reducible germs. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {S T Z : Set V} {p : V} {f g : V → ℂ}
variable {d : V → ℂ}

abbrev Normalization (Z : Set V) (p : V) :=
  ↥(integralClosure (LocalRing Z p) (Meromorphic Z p))

/-- Integral closure of the reduced local ring in its total ring of fractions. -/
theorem weak_normalization (hZ : AnalyticSetAt Z p) :
    Nonempty (WeakLocal Z p ≃ₐ[LocalRing Z p] Normalization Z p) := by
  have := weak_finite hZ
  obtain ⟨e,he⟩ := fraction_embedding (scalar_injective hZ) (weak_nz hZ) (weak_denominator hZ)
  exact fraction_normalization e he (integral_weak hZ)

def normalizationEquiv (hZ : AnalyticSetAt Z p) :
    WeakLocal Z p ≃ₐ[LocalRing Z p] Normalization Z p := (weak_normalization hZ).some

theorem normalization_finite (hZ : AnalyticSetAt Z p) :
    Module.Finite (LocalRing Z p) (Normalization Z p) := by
  have := weak_finite hZ
  exact Module.Finite.equiv (normalizationEquiv hZ).toLinearEquiv

/-- The comparison takes every weak germ to its actual meromorphic fraction. -/
theorem normalization_value (hZ : AnalyticSetAt Z p) (hf : WeakGerm (smooth Z) p f)
    (hd : AnalyticAt ℂ d p) (hg : AnalyticAt ℂ g p)
    (he : ∀ᶠ z in 𝓝 p, z ∈ smooth Z → f z * d z = g z) :
    (normalizationEquiv hZ (weakClass hf)).val *
      algebraMap _ (Meromorphic Z p) (residue Z p (germAt d p hd)) =
        algebraMap _ (Meromorphic Z p) (residue Z p (germAt g p hg)) := by
  have h := congrArg (normalizationEquiv hZ) ((weak_scalar_product hf hd hg).mpr he)
  rw [map_mul,AlgEquiv.commutes,AlgEquiv.commutes] at h
  exact congrArg Subtype.val h

theorem integral_iff_bounded (hZ : AnalyticSetAt Z p) (x : Meromorphic Z p)
    (hf : AnalyticAt ℂ f p) (hd : AnalyticAt ℂ d p)
    (hn : residue Z p (germAt d p hd) ∈ nonZeroDivisors (LocalRing Z p))
    (he : x * algebraMap _ (Meromorphic Z p) (residue Z p (germAt d p hd)) =
      algebraMap _ (Meromorphic Z p) (residue Z p (germAt f p hf))) :
    IsIntegral (LocalRing Z p) x ↔
      ∃ M : ℝ, ∀ᶠ z in 𝓝 p, z ∈ smooth Z → d z ≠ 0 → ‖f z / d z‖ ≤ M := by
  constructor
  · intro hx
    obtain ⟨M,hM⟩ := integral_bound hx hf hd he
    exact ⟨M,hM.mono fun _ hz hs => hz hs.1⟩
  · rintro ⟨M,hM⟩
    obtain ⟨g,hg,hge⟩ := weak_quotient hZ hf hd hn hM
    have hu := IsLocalization.map_units (Meromorphic Z p)
      (⟨_,hn⟩ : nonZeroDivisors (LocalRing Z p))
    have hx := hu.mul_left_inj.mp (he.trans (normalization_value hZ hg hd hf hge).symm)
    rw [hx]
    exact (normalizationEquiv hZ (weakClass hg)).property

/-- This identification is canonical even at the intersection of components. -/
theorem normalization_unique (hZ : AnalyticSetAt Z p)
    (e : WeakLocal Z p ≃ₐ[LocalRing Z p] Normalization Z p) :
    e = normalizationEquiv hZ := by
  obtain ⟨d,hd,he⟩ := weak_denominator hZ
  ext u
  obtain ⟨b,hb⟩ := he u
  have key (g : WeakLocal Z p ≃ₐ[LocalRing Z p] Normalization Z p) :
      (g u).val * algebraMap (LocalRing Z p) (Meromorphic Z p) d =
        algebraMap _ (Meromorphic Z p) b := by
    have h := congrArg g hb
    rw [map_mul,AlgEquiv.commutes,AlgEquiv.commutes] at h
    exact congrArg Subtype.val h
  exact (IsLocalization.map_units (Meromorphic Z p)
    (⟨_,hd⟩ : nonZeroDivisors (LocalRing Z p))).mul_left_inj.mp
      ((key e).trans (key (normalizationEquiv hZ)).symm)

end Oka.Third
