module

public import ANNS.ChapterIII.UnitaryPicardInjection
public import ANNS.ChapterIII.AmbientRealization
public import ANNS.ChapterIII.OpenGermGenerators
public import ANNS.ChapterII.ContinuousChernClass

/-! # ANNS III.2.137. Uniqueness of the exponential germ, including nilpotents -/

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

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

abbrev lineDomain : Opens (H 1) := ⊤
abbrev lineSpace := model lineDomain

def e0 (z : ℂ) : ℂ := Complex.exp (z * period)

theorem e0_value (z : ℂ) : e0 z = (Exp z).val := rfl

theorem e0_analytic (z : ℂ) : AnalyticAt ℂ e0 z :=
  (analyticAt_id.mul analyticAt_const).cexp

def eSection : (Atlas.domain lineDomain).Ring ⊤ :=
  (Atlas.domain lineDomain).ofGood ⊤ (fun x ↦ e0 (x.val 0)) (fun x _ ↦
    (Atlas.domain_iff (u := fun z : H 1 ↦ e0 (z 0)) (fun _ ↦ rfl)).mpr
      ((e0_analytic _).comp (Oka.Grauert.Coordinate.analytic_coord 0 x.val)))

/-- A local evaluation of the one-variable analytic ring above the given germ. -/
def Graph {R : LocRingSpC} {x : R.space} (z w : LocalRing R x) : Prop :=
  ∃ (p : lineDomain) (φ : LocalRing lineSpace p →+* LocalRing R x), IsLocalHom φ ∧
    (∀ c, φ (scalar lineSpace p c) = scalar R x c) ∧
    φ (globalGerm lineSpace p (coord lineDomain 0)) = z ∧
    φ (globalGerm lineSpace p eSection) = w

theorem value_map {y : T.space} (φ : LocalRing T y →+* LocalRing R x)
    [IsLocalHom φ] (hc : ∀ c, φ (scalar T y c) = scalar R x c) (s : LocalRing T y) :
    R.germValue x (φ s) = T.germValue y s := by
  have h := FiniteTaylor.local_pow φ (k:=1)
    (show s - scalar T y (T.germValue y s) ∈ IsLocalRing.maximalIdeal (LocalRing T y) ^ 1
      from by rw [pow_one]; exact remove_constant T y s)
  rw [pow_one,map_sub,hc,← R.germValue_eq_zero,map_sub,scalar_value,sub_eq_zero] at h
  exact h

theorem Graph.value {z w : LocalRing R x} (g : Graph z w) :
    R.germValue x w = e0 (R.germValue x z) := by
  obtain ⟨p,φ,hφ,hc,rfl,rfl⟩ := g
  rw [value_map φ hc,value_map φ hc,coord_value]
  exact Atlas.value eSection ⟨p,trivial⟩

theorem Graph.unique [IsNoetherianRing (LocalRing R x)] {z w v : LocalRing R x}
    (g : Graph z w) (h : Graph z v) : w = v := by
  obtain ⟨p,φ,hφ,hc,hz,rfl⟩ := g
  obtain ⟨q,ψ,hψ,hd,hz',rfl⟩ := h
  have ha : p = q := by
    apply Subtype.ext
    funext i
    have hh := congrArg (R.germValue x) (hz.trans hz'.symm)
    rw [value_map φ hc,value_map ψ hd,coord_value,coord_value] at hh
    exact Subsingleton.elim (0 : Fin 1) i ▸ hh
  subst q
  have he := local_ext p φ ψ (fun c => (hc c).trans (hd c).symm)
    (fun i => by rw [Subsingleton.elim i 0]; exact hz.trans hz'.symm)
  rw [he]

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
