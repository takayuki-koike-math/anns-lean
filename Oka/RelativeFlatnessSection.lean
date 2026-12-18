module

public import Oka.DepthMatrix
public import Oka.TopDegreeFree
public import Oka.ForsterLiftGenerators
public import Oka.ForsterAtPoint
public import Oka.AnnihilatorLocal
public import Oka.LocalDimensionStalkFibre

/-! The annihilator of a single global section as a locally finitely generated family of stalk ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

def sectionIdeal (s : Sec M ⊤) : IdealFamily.Ideals X.R :=
  fun x => LinearMap.ker (LinearMap.toSpanSingleton (X.LocalRing x)
    (G X.scalars M x) (atGerm s x))

theorem section_mem (s : Sec M ⊤) (x : X) (r : X.LocalRing x) :
    r ∈ sectionIdeal s x ↔ r • atGerm s x = 0 := Iff.rfl

theorem section_realize (s : Sec M ⊤) {r : X.LocalRing x} (t : r ∈ sectionIdeal s x)
    (i : V ≤ ⊤) (h : x ∈ V) :
    ∃ (W : Opens X) (j : W ≤ V) (hw : x ∈ W) (a : Coeff X.R W),
      StalkAnnihilator.Kills (fun _ : Unit => s) (j.trans i) a ∧
        StalkRing.germ X.R hw a = r := by
  obtain ⟨Z,k,hz,a,rfl⟩ := StalkRing.repr r h
  have e : ComplexStalk.germ X.scalars M hz (a • rst M (k.trans i) s) = 0 := by
    rw [← act_germ,ComplexStalk.at_res]
    exact t
  obtain ⟨W,hw,j,b⟩ := ComplexStalk.vanishes e
  refine ⟨W,j.trans k,hw,ρ X.R j a,?_,StalkRing.restrict X.R j hw a⟩
  intro _
  simpa only [rst_smul,rst_rst] using b

theorem section_local (m : Coherent X.R M) (s : Sec M ⊤) : IdealFamily.Local (sectionIdeal s) := by
  intro x
  obtain ⟨V,i,hv,J,fj,g,hg,e⟩ := StalkAnnihilator.solve m (fun _ : Unit => s)
    (show x ∈ (⊤ : Opens X) from trivial)
  refine ⟨V,hv,J,fj,g,fun y hy => le_antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨W,k,hw,a,ha,rfl⟩ := section_realize s hr i hy
    obtain ⟨T,l,ht,b,hb⟩ := e W k a ha y hw
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨fun j => StalkRing.germ X.R ht (b j),?_⟩
    have t := congrArg (StalkRing.germ X.R ht) hb
    simpa only [map_sum,map_mul,StalkRing.restrict] using t
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change act (StalkRing.germ X.R hy (g j)) (ComplexStalk.germ X.scalars M (i hy) s) = 0
  rw [← ComplexStalk.at_res X.scalars i hy,act_germ,hg j (),ComplexStalk.at_zero]
end Oka.Grauert.AnalyticSpace.RelativeFlatness
