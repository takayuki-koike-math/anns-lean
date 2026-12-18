module

public import Oka.LiftKernelTransport
public import Oka.FrameFormula

/-! The relations of a matrix of sections present its kernel simultaneously on all nearby stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable [Fintype I] [Fintype J] [Fintype K]

theorem kernel_rows (hr : Coherent S (SheafOfModules.unit S)) (v : I → Row S J U)
    (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L) (t : L → Row S I V),
      ∀ x : V, let _ := StalkRing.ring D x.val
        (matrix D t x.property).range = (matrix D v (i x.property)).ker := by
  obtain ⟨V,i,hv,L,fL,t,ht,gen⟩ := syzygies hr v hp
  refine ⟨V,i,hv,L,fL,t,?_⟩
  rintro ⟨x,hx⟩
  let _ := StalkRing.ring D x
  dsimp only
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨W,j,hw,u,hu⟩ := Locality.represent_family a hx
    rw [LinearMap.mem_ker,← show row hw u = a from funext hu,matrix_row D t j,
      matrix_row D v (j.trans i),mix_mix _ _ i,
      show (fun l => mix v i (t l)) = 0 from funext ht]
    funext k
    simp [row,mix]
  · intro a ha
    obtain ⟨W,j,hw,u,hu⟩ := Locality.represent_family a hx
    have e : row hw u = a := funext hu
    rw [LinearMap.mem_ker,← e,matrix_row D v (j.trans i)] at ha
    obtain ⟨T,k,hk,hz⟩ := row_vanishes ha
    rw [mix_cut] at hz
    obtain ⟨Z,m,hm,b,hb⟩ := gen T (k.trans j) (cut k u) hz x hk
    refine ⟨row hm b,?_⟩
    have h : mix t (m.trans (k.trans j)) b = cut m (cut k u) := funext hb
    rw [matrix_row D t (m.trans (k.trans j)),h,row_cut,row_cut,e]
end Oka.Grauert.Perfect
