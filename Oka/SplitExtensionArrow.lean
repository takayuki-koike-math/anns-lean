module

public import Oka.SplitExtensionProjection

/-! A morphism on the base spaces and a semilinear morphism of modules induce a morphism on the split extensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {B : Functions Y}
variable {T : Thickening R A} {E : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {M : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable (l : Layers.Lift T E g) (a : N ⟶ push l.σ M)
variable {U V W : Opens Y}

def mapPair (U : Opens Y) : Pair E N U →+* Pair T M (pre f U) where
  toFun t := make T M (pull l.σ U t.fst) (action a U t.snd)
  map_zero' := Pair.ext (map_zero _) (map_zero (action a U))
  map_one' := Pair.ext (map_one _) (map_zero (action a U))
  map_add' s t := Pair.ext (map_add _ _ _) (map_add (action a U) _ _)
  map_mul' s t := by
    refine Pair.ext (map_mul _ _ _) ?_
    change action a U (s.fst • t.snd + t.fst • s.snd) =
      s.fst • action a U t.snd + t.fst • action a U s.snd
    rw [map_add,map_smul,map_smul]

theorem map_res (i : V ≤ U) (s : Pair E N U) :
    mapPair l a V (cut E N i s) = cut T M (pre_le f i) (mapPair l a U s) :=
  Pair.ext (pull_res l.σ i s.fst).symm (action_res a i s.snd)

theorem map_incl (b : Coeff S U) :
    mapPair l a U (incl E N U b) = incl T M _ (pull l.σ U b) :=
  Pair.ext rfl (map_zero (action a U))

theorem map_nil (s : Sec N U) :
    mapPair l a U (nil E N U s) = nil T M _ (upstairs l.σ M U (action a U s)) :=
  Pair.ext (map_zero _) rfl

def arrow (m : M.IsFiniteType) (n : N.IsFiniteType) :
    Layers.Lift (thickening T M m) (thickening E N n) g where
  σ := ObjectProperty.homMk {
    app U := RingCat.ofHom (mapPair l a U.unop)
    naturality := by
      intro U V i
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      exact map_res l a i.unop.le s }
  square U s := l.square U (proj E N U s)

theorem arrow_linear (m : M.IsFiniteType) (n : N.IsFiniteType)
    {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤} (h : Preserves l d c) :
    Preserves (arrow l a m n) (scalars T M d) (scalars E N c) := by
  apply (preserves_iff _).mpr
  intro w
  exact (map_incl l a (c w)).trans
    (congrArg (incl T M ⊤) ((preserves_iff l).mp h w))
end Oka.Grauert.SplitExtension
