module

public import Oka.NaturalClosedFibre

/-! Without scalar choices, a higher direct image supported at one point vanishes there iff the ordinary cohomology vanishes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Reduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}

variable (M) (q : ℕ) (p : Y)


theorem point_off {p : Y} (h : PointSupported p L) :
    p ∉ moduleSupport L ↔ Subsingleton (Sec L ⊤) := by
  constructor
  · intro e
    have k : (⊤ : Opens Y) ≤ offSupport L := by
      intro y _ hy
      exact e ((show y = p from h hy) ▸ hy)
    have z : ZeroOn L ⊤ := ZeroOn.mono (zero_off L) k
    exact ⟨fun x y => (z le_rfl x).trans (z le_rfl y).symm⟩
  · intro hs he
    have zero := (IsZero.iff_id_eq_zero _).mp (PointSupported.isZero h hs)
    exact he ⟨⊤,trivial,fun {_} _ s => congrArg (fun α => action α _ s) zero⟩

theorem off_iff [T1Space Y] (h : Serre.OverPoint f p M) :
    p ∉ moduleSupport (((direct σ).rightDerived q).obj M) ↔ Subsingleton ((under M).H q) := by
  let e := Canonical.compare (injectiveResolution M) σ h q
  rw [point_off (Serre.over_direct σ h q)]
  exact ⟨fun v => ⟨fun _ _ => e.symm.injective (v.elim _ _)⟩,
    fun v => ⟨fun _ _ => e.injective (v.elim _ _)⟩⟩

theorem fibre_off_iff [T1Space Y] [T2Space X] (h : Serre.OverPoint f p M) :
    p ∉ moduleSupport (((direct σ).rightDerived q).obj M) ↔
      Subsingleton ((OnFibre.restrict f p M).H q) := by
  let e := ClosedSupport.cohomology (OnFibre.closed f p)
    (ClosedSupport.supported (OnFibre.supported h)) q
  rw [off_iff σ M q p h]
  exact ⟨fun v => ⟨fun _ _ => e.symm.injective (v.elim _ _)⟩,
    fun v => ⟨fun _ _ => e.injective (v.elim _ _)⟩⟩

end Oka.Grauert.Reduction
