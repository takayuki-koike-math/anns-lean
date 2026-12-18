module

public import Oka.AnalyticGermMaps
public import Oka.ProductAtlas
public import Oka.ProductPairing

/-! Projection and slice homomorphisms of local rings, evaluated on total representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

/-- Local ring of the analytic product. -/
abbrev P (a : Atlas A) (b : Atlas B) (x : X) (y : Y) :=
  baseStalk (product a b) (x,y)

abbrev fst (x : X) (y : Y) : baseStalk A x →+* P a b x y :=
  onStalk (fstMap a b) (x,y)

abbrev snd (x : X) (y : Y) : baseStalk B y →+* P a b x y :=
  onStalk (sndMap a b) (x,y)

abbrev atLeft (x : X) (y : Y) : P a b x y →+* baseStalk B y :=
  onStalk (pairMap a b b (constMap b A x) (Grauert.Map.id B)) y

abbrev atRight (x : X) (y : Y) : P a b x y →+* baseStalk A x :=
  onStalk (pairMap a b a (Grauert.Map.id A) (constMap a B y)) x

theorem rep_fst {s : baseStalk A x} (y : Y) (h : Rep A s f) :
    Rep (product a b) (fst a b x y s) (fun z => f z.1) :=
  Rep.pull (fstMap a b) (x := (x,y)) h

theorem rep_snd {s : baseStalk B y} (x : X) (h : Rep B s g) :
    Rep (product a b) (snd a b x y s) (fun z => g z.2) :=
  Rep.pull (sndMap a b) (x := (x,y)) h

theorem rep_atLeft {s : P a b x y} (h : Rep (product a b) s H) :
    Rep B (atLeft a b x y s) (fun w => H (x,w)) :=
  Rep.pull (pairMap a b b (constMap b A x) (Grauert.Map.id B)) (x := y) h

theorem rep_atRight {s : P a b x y} (h : Rep (product a b) s H) :
    Rep A (atRight a b x y s) (fun z => H (z,y)) :=
  Rep.pull (pairMap a b a (Grauert.Map.id A) (constMap a B y)) (x := x) h

theorem scalar_compat (x : X) (y : Y) (z : ℂ) :
    fst a b x y (scalar a x z) = snd a b x y (scalar b y z) :=
  (rep_fst a b y (rep_const a z)).unique (rep_snd a b x (rep_const b z))

theorem retractLeft (x : X) (y : Y) (s : baseStalk B y) :
    atLeft a b x y (snd a b x y s) = s := by
  obtain ⟨g,h⟩ := represents s
  exact (rep_atLeft a b (rep_snd a b x h)).unique h

theorem retractRight (x : X) (y : Y) (s : baseStalk A x) :
    atRight a b x y (fst a b x y s) = s := by
  obtain ⟨f,h⟩ := represents s
  exact (rep_atRight a b (rep_fst a b y h)).unique h
end Oka.Grauert.ProductGerm
