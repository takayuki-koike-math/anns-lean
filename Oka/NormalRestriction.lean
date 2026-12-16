module

public import Oka.CompactAction
public import Oka.GrauertNuclearCriterion

/-! Normal expansion over smaller base opens. The gauge and bounds for sequences of lifts are consequences of continuity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein Series Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {B D B' D' L : SheafOfModules.{0} A.R}
variable {d : B ⟶ D} {d' : B' ⟶ D'} {b' : L ⟶ B'}
variable {r : B ⟶ B'} {t : D ⟶ D'} {P : Columns D U J} {i : V ≤ U}
variable {h : r ≫ d' = d ≫ t} {h' : b' ≫ d' = 0}
variable {S : Source (bdry h' (P.image t) i).toAddMonoidHom (shrink h P i).toAddMonoidHom}
variable {z : ℕ → Z d' (P.image t) i} {m : Majorant (Coeff A.R V) S z}


theorem zcut_smul (k : W ≤ V) (x : Z d P i) (a : Coeff A.R V) :
    zcut k (a • x) = ρ A.R k a • zcut k x :=
  Subtype.ext (Prod.ext (rst_smul _ _ _ _) (funext fun _ => map_mul _ _ _))

/-- Local topological module data for taking sums with holomorphic coefficients. -/
structure NormalModule (sm : Montel.Smooth A) (H : Type) [AddCommGroup H]
    [Module (Coeff A.R W) H] where
  topology : TopologicalSpace H
  add : IsTopologicalAddGroup H
  haus : T2Space H
  first : FirstCountableTopology H
  probes : Probes H
  action : Montel.Action (W := W) sm probes

/-- The change of base condition is an expansion in restrictions of cycles
on the large open, with coefficients normally summable on the small one. -/
structure NormalRestriction (sm : Montel.Smooth A) (m : Majorant (Coeff A.R V) S z)
    (k : W ≤ V) where
  cycles : NormalModule (W := W) sm (Z d' (P.image t) (k.trans i))
  prev : NormalModule (W := W) sm (Sec L W)
  act :
    let _ := cycles.topology
    ContinuousConstSMul (Coeff A.R W) (Z d' (P.image t) (k.trans i))
  bd :
    let _ := cycles.topology
    let _ := prev.topology
    Continuous (bdry h' (P.image t) (k.trans i))
  restrict :
    let _ := S.target.metric
    let _ := cycles.topology
    Continuous (zcutHom (d := d') (P.image t) i k)
  back :
    let _ := S.domain.metric
    let _ := prev.topology
    Continuous (fun x : Sec L V × S.L => rst L k x.1)
  expand :
    let _ := cycles.topology
    ∀ x : Z d P (k.trans i), ∃ (v : ℕ → S.L) (a : ℕ → Coeff A.R W) (c : ℝ),
      0 ≤ c ∧ (∀ n, m.bound (v n) ≤ c) ∧
      (∀ K : Compacts W, Summable fun n => ‖Montel.samples A W (a n) K‖) ∧
      HasSum (fun n => a n • shrink h P (k.trans i) (zcut k (S.p (v n))))
        (shrink h P (k.trans i) x)

variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {sm : Montel.Smooth A}

def NormalRestriction.change {k : W ≤ V} (D : NormalRestriction sm m k)
    (hn : ∀ a, 0 ≤ m.size a) (e : ∀ a (x : W), ‖A.ev ⟨x.val,k x.property⟩ a‖ ≤ m.size a) :
    m.Change (ρ A.R k) (zcutHom (P.image t) i k) (zcut k) (rst L k)
      (bdry h' (P.image t) (k.trans i)) (shrink h P (k.trans i)) where
  gauge := Montel.gauge (sm W).some
  target := D.cycles.topology
  add := D.cycles.add
  haus := D.cycles.haus
  act := D.act
  probes := D.cycles.probes
  source := D.prev.topology
  addL := D.prev.add
  hausL := D.prev.haus
  probesL := D.prev.probes
  bd := D.bd
  restrict := D.restrict
  linear a x := zcut_smul k x a
  comm x := zcut_shrink h k x
  scaled := by
    intro K a
    change Compacts W at K
    change ‖Montel.samples A W (ρ A.R k a) K‖ ≤ _
    apply (ContinuousMap.norm_le _ (hn a)).mpr
    intro y
    change ‖A.ev y.val (ρ A.R k a)‖ ≤ _
    rw [A.res]
    exact e _ _
  bounded := by
    let _ := D.cycles.topology
    let _ := D.cycles.first
    let _ := S.target.metric
    apply D.cycles.action.bounded
    have ht : Tendsto z atTop (𝓝 0) := m.atom
    simpa only [map_zero,Function.comp_def] using! (D.restrict.tendsto _).comp ht
  lifts := by
    let _ := D.prev.topology
    let _ := D.prev.first
    let _ := S.domain.metric
    intro w hw
    apply D.prev.action.bounded
    have ht : Tendsto w atTop (𝓝 0) := hw
    simpa only [Prod.fst_zero,rst_zero,Function.comp_def] using! (D.back.tendsto _).comp ht
  basechange := D.expand

end Oka.Grauert
