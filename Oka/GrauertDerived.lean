module

public import Oka.GrauertDescent
public import Oka.FiniteGrauert

/-! Comparison with the derived direct image in the category of sheaves of
modules. The comparison need only hold over test opens near a base point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
variable {C D : Tower R} {r : Restriction C D} {U₀ : Opens Y} {basis : Tests U₀}
variable {q n m : ℕ} {P : Columns (C.X (n+1)) U J}



theorem close_of_comm (r : Restriction C D) (x : Sec (C.X n) V)
    (hx : action (C.d n) V x = 0) :
    action (D.d n) V (action (r.r n) V x) = 0 := by
  rw [action_comp,r.comm,← action_comp,hx,map_zero]

/-- Pull a local computation back along a chain comparison. -/
def Model.compare (H : Model (D.d q) (D.d (q+1)) M U₀)
    (h : Comparison r basis) : Model (C.d q) (C.d (q+1)) M U₀ where
  cl i x hx := H.cl i (action (r.r (q+1)) _ x) (close_of_comm r x hx)
  onto := by
    intro V i s p hp
    obtain ⟨W,k,hw,x,hx,e⟩ := H.onto i s p hp
    obtain ⟨T,j,ht,hg⟩ := basis.small (k.trans i) p hw
    have hz : action (D.d (q+1)) T (rst _ j x) = 0 := by rw [action_res,hx,rst_zero]
    obtain ⟨a,z,hz',ha⟩ := (h (q+1) (j.trans (k.trans i)) hg).1 _ hz
    refine ⟨T,j.trans k,ht,z,hz',?_⟩
    change rst _ j x = action (D.d q) T a + _ at ha
    refine (H.boundary _ _ (rst _ j x) _ hz ⟨-a,by rw [map_neg,ha]; abel⟩).trans ?_
    rw [H.res (k.trans i) _ _ hx,e,rst_rst]
  res := by
    intro V W i j x hx hx'
    refine Eq.trans ?_ (H.res i j _ (close_of_comm r x hx)
      (by rw [action_res,close_of_comm r x hx,rst_zero]))
    congr 1
    exact action_res _ _ _
  sum := by
    intro V W I fI i g hg j a ha
    let t := fun l => action (r.r (q+1)) V (g l)
    have ht := fun l => close_of_comm r _ (hg l)
    have he : action (D.d (q+1)) W (lin t j a) = 0 := by
      rw [lin_act,show (fun l => action (D.d (q+1)) V (t l)) = 0 from funext ht]
      simp [lin]
    refine Eq.trans ?_ (H.sum i t ht j a he)
    congr 1
    exact lin_act _ _ _ _
  boundary := by
    rintro V i x y hx hy ⟨z,hz⟩
    refine H.boundary _ _ _ _ _ ⟨action (r.r q) _ z,?_⟩
    rw [action_comp,r.comm,← action_comp,hz,map_sub]
  exact := by
    intro V i x hx
    rw [H.exact]
    constructor
    · intro hz p hp
      obtain ⟨W,k,hw,y,hy⟩ := hz p hp
      obtain ⟨T,j,ht,hg⟩ := basis.small (k.trans i) p hw
      have e : action (D.d q) T (rst _ j y) =
          action (r.r (q+1)) T (rst _ (j.trans k) x) := by
        rw [action_res,hy,rst_rst,action_res]
      obtain ⟨z,hz⟩ := (h (q+1) (j.trans (k.trans i)) hg).2 _
        (by rw [action_res,hx,rst_zero]) _ e
      exact ⟨T,j.trans k,ht,z,hz⟩
    · intro hz p hp
      obtain ⟨W,k,hw,y,hy⟩ := hz p hp
      exact ⟨W,k,hw,action (r.r q) _ y,by rw [action_comp,r.comm,← action_comp,hy,action_res]⟩

variable (K : CochainComplex (SheafOfModules.{0} R) ℕ)

def ofComplex : Tower R where
  X n := K.X (n-1)
  d n := K.d (n-1) n
  start := K.shape 0 0 (by simp)
  sq _ := K.d_comp_d _ _ _

def compareHomology (q : ℕ) : K.homology q ≅ (K.sc' (q-1) q (q+1)).homology :=
  K.homologyIsoSc' _ _ _ (by cases q <;> simp) (by simp)

def classModel (q : ℕ) (U : Opens Y) :
    Model ((ofComplex K).d q) ((ofComplex K).d (q+1)) (K.sc' (q-1) q (q+1)).homology U :=
  Homology.model (K.sc' (q-1) q (q+1)) U

def Computation (C : Tower R) (q : ℕ) (p : Y) : Prop :=
  ∃ (U : Opens Y) (basis : Tests U) (E F : Tower R)
    (ρ : Restriction E F) (c : Restriction E C) (m : ℕ),
    p ∈ U ∧ q+1 ≤ m ∧ Comparison c basis ∧ Comparison ρ basis ∧ Estimates ρ basis p m

theorem homology_coherent (hr : Coherent R (SheafOfModules.unit R))
    (q : ℕ) (h : ∀ p : Y, Computation (ofComplex K) q p) :
    Coherent R (K.homology q) := by
  apply Transfer.coherent_via_iso (compareHomology K q)
  apply coherent hr q
  intro p
  obtain ⟨U,b,E,F,s,c,m,hp,hq,hc,hρ,a⟩ := h p
  exact ⟨U,b,E,F,s,m,hp,hq,⟨(classModel K q U).compare hc⟩,hρ,a⟩
end

open AnalyticSheaf Transfer SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M N : SheafOfModules.{0} R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

abbrev derivedComplex (M : SheafOfModules.{0} R) :=
  ((direct σ).mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution M).cocomplex

theorem derived_coherent (hs : Coherent S (SheafOfModules.unit S)) (q : ℕ)
    (h : ∀ p : Y, Computation (ofComplex (derivedComplex σ M)) q p) :
    Coherent S (((direct σ).rightDerived q).obj M) :=
  Transfer.coherent_via_iso ((injectiveResolution M).isoRightDerivedObj (direct σ) q)
    (homology_coherent _ hs q h)

end Oka.Grauert
