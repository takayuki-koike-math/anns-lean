module

public import Oka.GrauertClasses
public import Oka.EvaluatedLifting

/-! Lift a row of coefficients locally across a finite extension of sheaves of rings and compute its evaluation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections Stein.Thickening
variable {X : Type} [TopologicalSpace X]
variable {R S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (φ : R ⟶ S) {M : SheafOfModules.{0} S}
variable {U V W D : Opens X} {p : X} {I J L : Type}

abbrev forget (M : SheafOfModules.{0} S) : SheafOfModules.{0} R :=
  push (f := 𝟙 (TopCat.of X)) φ M

abbrev algebra : SheafOfModules.{0} R := forget φ (SheafOfModules.unit S)

theorem finite (h : (forget φ M).IsFiniteType) : M.IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨U,hp,I,fi,g,t⟩ := generating h p
  refine ⟨U,hp,I,fi,g,?_⟩
  intro W i s x hx
  obtain ⟨D,j,hd,c,e⟩ := t.expand i s x hx
  exact ⟨D,j,hd,(Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨fun l => Evaluated.part φ D (c l),e⟩⟩

variable (g : J → Sec (algebra φ) U) [Fintype J]

def collect (i : V ≤ U) (a : I × J → Coeff R V) (k : I) : Coeff S V :=
  lin (M := algebra φ) g i (fun l => a (k,l))

theorem lift_all [Fintype I] (h : Generates (algebra φ) g) (i : V ≤ U)
    (a : I → Coeff S V) (hp : p ∈ V) :
    ∃ (W : Opens X) (j : W ≤ V), p ∈ W ∧ ∃ b : I × J → Coeff R W,
      ∀ k, collect φ g (j.trans i) b k = ρ S j (a k) := by
  choose D m hd c e using fun k => h.expand i (a k) p hp
  obtain ⟨W,j,hw,r⟩ := refine_all hp hd
  refine ⟨W,j,hw,fun v => ρ R (r v.1) (c v.1 v.2),?_⟩
  intro k
  exact (lin_cut (M := algebra φ) g _ (c k) (r k)).symm.trans
    ((congrArg (rst (algebra φ) (r k)) (e k)).trans
      (rst_rst (algebra φ) (r k) (m k) (a k)))

variable [Fintype I]

theorem collect_iff (s : I → Sec M U) (i : V ≤ U) (a : I × J → Coeff R V) :
    Equation M s i (collect φ g i a) ↔
    Equation (forget φ M) (fun z : I × J =>
      (show Coeff S U from g z.2) • s z.1) i a := by
  let b : J → Coeff S U := g
  change (∑ k, (∑ l, Evaluated.part φ V (a (k,l)) * ρ S i (b l)) • rst M i (s k)) = 0 ↔
    (∑ z : I × J, Evaluated.part φ V (a z) • rst M i (b z.2 • s z.1)) = 0
  simp only [Fintype.sum_prod_type,Finset.sum_smul,rst_smul,mul_smul]

omit [Fintype I] in
theorem collect_mix [Fintype L] (B : L → I × J → Coeff R V)
    (i : V ≤ U) (j : W ≤ V) (c : L → Coeff R W) (k : I) :
    (∑ l, Evaluated.part φ W (c l) * ρ S j (collect φ g i (B l) k)) =
      collect φ g (j.trans i) (mix B j c) k :=
  (lin_mix (M := algebra φ) (fun l t => B l (k,t)) g i j c).symm
end Oka.Grauert.FiniteExtension
