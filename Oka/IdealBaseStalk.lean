module

public import Oka.IdealBaseDerived

/-! Quotient presentations at a point can be tested before or after transport by a stalk isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

def At (P : Ideals S) (v : M ⟶ N) (p : Y) : Prop :=
  Function.Surjective (morph c p v) ∧ ∀ x, morph c p v x = 0 ↔ x ∈ part c P M p

theorem Presents.at_stalk {v : M ⟶ N} (h : Presents c P v) (p : Y) : At c P v p :=
  ⟨(FormalLifts.stalk_epi c v).mp h.1 p,h.2 p⟩

theorem presents_iff {v : M ⟶ N} : Presents c P v ↔ ∀ p, At c P v p :=
  ⟨fun h => h.at_stalk c,fun h =>
    ⟨(FormalLifts.stalk_epi c v).mpr fun p => (h p).1,fun p => (h p).2⟩⟩

variable {L : SheafOfModules.{0} S} {v : M ⟶ N} {t : M ⟶ L} {w : N ⟶ L}

theorem At.comp (h : At c P v p) (e : v ≫ w = t) (i : Function.Bijective (morph c p w)) :
    At c P t p := by
  subst t
  constructor
  · intro z
    obtain ⟨y,rfl⟩ := i.2 z
    obtain ⟨x,rfl⟩ := h.1 y
    exact ⟨x,ComplexStalk.comp c v w x⟩
  intro x
  rw [ComplexStalk.comp,← h.2]
  exact ⟨fun z => i.1 (z.trans (map_zero _).symm),fun z => by rw [z,map_zero]⟩

theorem At.bijective (h : At c P v p) (k : At c P t p) (e : v ≫ w = t) :
    Function.Bijective (morph c p w) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x,rfl⟩ := h.1 y
    exact (h.2 x).mpr ((k.2 x).mp (by rw [← e,ComplexStalk.comp]; exact hy))
  intro z
  obtain ⟨x,rfl⟩ := k.1 z
  exact ⟨morph c p v x,by rw [← e,ComplexStalk.comp]⟩

theorem At.congr (h : At c P v p) (e : P p = Q p) : At c Q v p :=
  ⟨h.1,fun x => by rw [h.2,part_eq c M p e]⟩
end Oka.Grauert.IdealFamily
