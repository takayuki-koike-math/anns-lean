module

public import ANNS.ChapterIII.SpaceBundleSections
public import ANNS.ChapterIII.ComplexSpacePeak
public import ANNS.ChapterIII.LogSectionPotentials

/-! # ANNS III.2.197. Coordinates of a global section in a unitary holomorphic framing -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology
open Descent Descent.Frame Potentials Plurisubharmonic Plurisubharmonic.Space Plurisubharmonic.Poles
variable {X : LocRingSpC} {U V W : Opens X.space} {M : Modules.Mod X.space.toRingedSpace}
variable (b : Framing M)

/-- Norm-one transition functions in a holomorphic framing of the given module.
Local constancy need not be assumed for the estimate. -/
def Unitary : Prop := ∀ i j (p : ↥(b.family i ⊓ b.family j)),
  ‖X.value p (coeff (b.frame i) (b.frame j) inf_le_left inf_le_right)‖ = 1

theorem covers (p : X.space) : ∃ i, p ∈ b.family i := by
  have hp : p ∈ iSup b.family := by rw [b.total];trivial
  exact Opens.mem_iSup.mp hp

abbrev H0 (M : Modules.Mod X.space.toRingedSpace) := sec M ⊤

def localValue (s : H0 M) (i : b.I) : Sections X.space (b.family i) :=
  val (b.frame i) le_rfl (resM le_top s)

theorem restrict_local (s : H0 M) (i : b.I) (l : U ≤ b.family i) :
    resR l (localValue b s i) = val (b.frame i) l (resM le_top s) := by
  unfold localValue
  rw [← val_res,res_comp]

theorem value_res (l : V ≤ U) (x : V) (s : Sections X.space U) :
    X.value x (resR l s) = X.value (U:=U) ⟨x.val,l x.property⟩ s :=
  LocRingSpC.value_res l s x

theorem coordinate (s : H0 M) (i j : b.I) (a : U ≤ b.family i) (c : U ≤ b.family j) :
    resR a (localValue b s i) =
      resR c (localValue b s j) * coeff (b.frame i) (b.frame j) a c := by
  rw [restrict_local,restrict_local,coeff,← smul_eq_mul,← map_smul,← map_smul,
    smul_eq_mul,mul_one,vec_val]

def sample (s : H0 M) (i : b.I) (p : X.space) (hp : p ∈ b.family i) : ℂ :=
  X.value (U:=b.family i) ⟨p,hp⟩ (localValue b s i)

theorem same_norm (d : Unitary b) (s : H0 M) (i j : b.I) (p : X.space)
    (hi : p ∈ b.family i) (hj : p ∈ b.family j) :
    ‖sample b s i p hi‖ = ‖sample b s j p hj‖ := by
  let x : ↥(b.family i ⊓ b.family j) := ⟨p,hi,hj⟩
  have k := congrArg (X.value x) (coordinate b s i j inf_le_left inf_le_right)
  rw [map_mul,value_res,value_res] at k
  unfold sample
  rw [k,norm_mul,d i j x,mul_one]

def atPoint (s : H0 M) (p : X.space) : ℂ :=
  sample b s (covers b p).choose p (covers b p).choose_spec

theorem atPoint_norm (d : Unitary b) (s : H0 M) (i : b.I) (p : b.family i) :
    ‖atPoint b s p.val‖ = ‖X.value p (localValue b s i)‖ :=
  same_norm b d s _ i p.val (covers b p.val).choose_spec p.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

