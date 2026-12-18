module

public import Oka.AnalyticSpacePatchExtension
public import Oka.RingedChartCoherence

/-! Residues of compatible germs agree across charts. Coherence descends from the chart domains. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

theorem openChart (i : X × Z) : Ringed.OpenChart (arrow i) where
  embedding := (chart i).embedding
  sections _ h := view_bijective (i := i) h

theorem coherent (X Z : AnalyticSpace) :
    Coherent (sheaf X Z) (SheafOfModules.unit (sheaf X Z)) := by
  apply Ringed.OpenChart.coherent
  intro p
  exact ⟨(chart p).source,_,_,_,arrow p,openChart p,(chart p).source.coherent,chart_mem p⟩

def residueAt (i : X × Z) (x : (chart i).region P) : Coeff (sheaf X Z) P →+* ℂ :=
  ((chart i).source.residue x.val).comp (atChart i x)

theorem residue_eq (x : (chart i).region P) (y : (chart j).region P)
    (h : (chart i).base x.val = (chart j).base y.val) (s : Coeff (sheaf X Z) P) :
    residueAt i x s = residueAt j y s := by
  let f := pointIn (X := (chart i).source) x.val
  let g := pointIn (X := (chart j).source) y.val
  have k : Related f g :=
    ⟨reduced_ext fun _ => congrArg Prod.fst h,reduced_ext fun _ => congrArg Prod.snd h⟩
  have a : Regular (show sections P from s).val := (show sections P from s).property
  have d := a.2 i j f g k star x.property y.property
  exact (f.residue star _).symm.trans
    ((congrArg (pt.residue star) d).trans (g.residue star _))

theorem representative (p : P) :
    ∃ x : (chart p.val).region P, (chart p.val).base x.val = p.val := by
  obtain ⟨y,h⟩ := chart_mem p.val
  exact ⟨⟨y,show (chart p.val).base y ∈ P from h.symm ▸ p.property⟩,h⟩

def residue (p : P) : Coeff (sheaf X Z) P →+* ℂ :=
  residueAt p.val (representative p).choose

theorem residue_view (x : (chart i).region P) (p : P) (e : (chart i).base x.val = p.val)
    (s : Coeff (sheaf X Z) P) :
    (chart i).source.residue x.val (germ (chart i).source.R x.property (view i P s)) =
      residue p s := by
  rw [view_germ]
  exact residue_eq x _ (e.trans (representative p).choose_spec.symm) s

theorem residue_res (l : Q ≤ P) (p : Q) (s : Coeff (sheaf X Z) P) :
    residue p (ρ (sheaf X Z) l s) = residue (⟨p.val,l p.property⟩ : P) s := by
  let x := (representative p).choose
  let y : (chart p.val).region P := ⟨x.val,l x.property⟩
  exact residue_eq y _ ((representative p).choose_spec.trans
    (representative (⟨p.val,l p.property⟩ : P)).choose_spec.symm) s
end ProductPatch
end Oka.Grauert.AnalyticSpace
