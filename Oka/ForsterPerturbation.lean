module

public import Oka.ForsterOpenDrop

/-! Prescribed leading sections can be adjusted through an auxiliary coherent sheaf at a closed discrete family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

theorem fibreMap_comp (g : L ⟶ M) (f : M ⟶ N) (x : X) (v : fibre L x) :
    fibreMap (g ≫ f) x v = fibreMap f x (fibreMap g x v) := by
  obtain ⟨v,rfl⟩ := (multiples X.T X.scalars L x).mkQ_surjective v
  obtain ⟨V,_,h,w,rfl⟩ := ComplexStalk.repr v (show x ∈ (⊤ : Opens X) from trivial)
  change residue N x (morph X.scalars x (g ≫ f) _) =
    residue N x (morph X.scalars x f (morph X.scalars x g _))
  rw [morph_germ,morph_germ,morph_germ]
  rfl

theorem fibreValue_add (s t : Sec M ⊤) (x : X) :
    fibreValue (s+t) x = fibreValue s x + fibreValue t x := by
  unfold fibreValue JetInterpolation.atPoint
  rw [at_add,map_add]

theorem fibreValue_action (g : L ⟶ M) (s : Sec L ⊤) (x : X) :
    fibreValue (action g ⊤ s) x = fibreMap g x (fibreValue s x) := by
  unfold fibreValue JetInterpolation.atPoint
  rw [fibreMap_apply,morph_germ]

def OntoOn (g : L ⟶ M) (U : Set X) : Prop := ∀ x ∈ U, Function.Surjective (fibreMap g x)

theorem OntoOn.comp_epi {g : L ⟶ M} (h : OntoOn g U) (f : M ⟶ N) [Epi f] :
    OntoOn (g ≫ f) U := by
  intro x hx v
  obtain ⟨w,rfl⟩ := fibreMap_onto f x v
  obtain ⟨z,rfl⟩ := h x hx w
  exact ⟨z,fibreMap_comp _ _ _ _⟩

theorem adjust_one (H : IsStein X.A) (m : Coherent X.R M) (l : Coherent X.R L) (g : L ⟶ M)
    (a : EstimateOn M U (k+1)) (u : IsOpen U) (b : OntoOn g U) (t : Sec M ⊤) :
    ∃ s : Sec L ⊤, EstimateOn (quotient (fun _ : Unit => t + action g ⊤ s)) U k := by
  obtain ⟨E,c,d,i,p,h⟩ := cuts_on m u (k+1)
  obtain ⟨v,j⟩ := nonzero_fibres H m c d p
  choose w hw using fun x : E => b x (i x.property) (fibreValue v x - fibreValue t x)
  obtain ⟨s,hs⟩ := prescribe_fibres H l c d w
  let r := fun _ : Unit => t + action g ⊤ s
  refine ⟨s,cuts_on_drop m a h (quotientMap r) ?_⟩
  intro x hx
  refine number_lt m (quotient_coherent m r) (quotientMap r) (fibreValue (r ()) x) ?_
    (quotient_vanishes r () x)
  have z : fibreValue s x = w ⟨x,hx⟩ := hs ⟨x,hx⟩
  have e : fibreMap g x (w ⟨x,hx⟩) = fibreValue v x - fibreValue t x := hw ⟨x,hx⟩
  dsimp only [r]
  rw [fibreValue_add,fibreValue_action,z,e,add_sub_cancel]
  exact j x hx
end Oka.Grauert.Forster
