/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeGeometry
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! All cohomological degrees of the nonopposite Segre table.
Above twice the fibre dimension, the trivial count caps the amplitude
while the ordinary Fourier inequality still controls the support. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

def segreNonoppositeRow (j : Fin 6) : ℝ × ℕ := ( (7+(j.val:ℝ))/2, (![0,2,4,6,9,11] : Fin 6 → ℕ) j)

def segreNonoppositeTable : List (ℝ × ℕ) := finiteSupportTable segreNonoppositeRow

theorem segreNonopposite_quarter : ∀ a∈segreNonoppositeTable,5*a.1-a.2≤19 := by
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem segreNonoppositeRow a).mp ha
  fin_cases i <;> norm_num [segreNonoppositeRow]

def segreLayerRow (e : Fin 5) (i : Fin 13) : Fin 6 :=
  ⟨max 3 (min (2*e.val) i.val)-3,by have := e.isLt; omega⟩

private def segreBaseCost (e : Fin 5) : ℕ := ![0,0,0,2,6] e

private theorem segreOrdinaryComparison (e : Fin 5) (i : Fin 13) (h₃ : ¬(e.val=3 ∧ i.val=6)) (h₄ : ¬(e.val=4 ∧ i.val=8)) :
    (segreNonoppositeRow (segreLayerRow e i)).2≤segreBaseCost e+min 8 (i.val-e.val) := by
  exact (by decide : ∀ (x : Fin 5) (y : Fin 13),¬(x.val=3 ∧ y.val=6) → ¬(x.val=4 ∧ y.val=8) →
    (segreNonoppositeRow (segreLayerRow x y)).2≤segreBaseCost x+min 8 (y.val-x.val)) e i h₃ h₄

private theorem segreJointCost {k : Type} [Field k] [IsAlgClosed k] {b j d : ℕ}
    (S : Set (Vec k 8)) (base : codimAtLeast S j) (cap : j≤8) (capD : d≤8) (E : Vec k 8 → Set (Vec k 8))
    (cx : complexity (joint E) b) (land : ∀ y,(E y).Nonempty → y∈S) (fib : ∀ y,(E y).Nonempty → codimAtLeast (E y) d) :
    codimAtLeast (joint E) (j+d) := by
  have bound := incidence_dimension_over_head (a:=8-j) (d:=8-d) (joint E) cx S (segreDim_of_codim base)
    (fun z hz ↦ land _ ⟨back (m:=8) z,hz⟩) (fun y ↦ by
      have eq : {w | Fin.append y w∈joint E}=E y := by ext w; simp [joint,-Fin.natAdd_eq_addNat]
      rw [eq]
      rcases (E y).eq_empty_or_nonempty with empty|non
      · exact Or.inl empty
      · exact segreDim_of_codim (fib y non))
  refine Or.inr ⟨by omega,?_⟩
  simpa only [show 8-j+(8-d)=(8+8)-(j+d) by omega] using affineDim_le_of_dimAtMost (d:=8-j+(8-d)) bound

private theorem segreBaseStratum {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 4 4)
    (geo : SegreEndpointGeometry M) (e : Fin 5) :
    codimAtLeast {y : Vec k 8 | affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=e.val} (segreBaseCost e) := by
  have whole (d : ℕ) : codimAtLeast {y : Vec k 8 | affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=d} 0 :=
    Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 8)⟩
  fin_cases e
  · exact whole 0
  · exact whole 1
  · exact whole 2
  · refine codim_subset ?_ geo.three le_rfl
    intro y hy
    exact (show affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=(3:ℕ) from hy).ge
  · refine codim_subset ?_ geo.four le_rfl
    intro y hy
    exact (show affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=(4:ℕ) from hy).ge

def segreStalkLayer {k : Type} [Field k] [Fintype k] (H : EtaleData) (T : Twists k 8 6 8) (ψ : AddChar k ℂ)
    (e i : ℕ) : Set (Vec (Alg k) (8+8)) := joint (fun y ↦ {w | affineDim (T.domain y)=e ∧ H.rank T.family ψ (Fin.append y w) i≠0})

theorem segreTwists_finite {k : Type} [Field k] (M : NormalForms (Alg k) 4 4) (T : Twists k 8 6 8)
    (domain : ∀ y,T.domain y=twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))
    (output : ∀ y x,T.D y x=segreEndpointCoefficients M (front (n:=4) y) x) : T.finiteFibres := by
  intro y w
  apply Set.Subsingleton.finite
  intro x hx x' hx'
  apply twoEndpointFiber_injOn M _ _ ((domain y) ▸ hx.1) ((domain y) ▸ hx'.1)
  exact (splitEndpointCoordinates (Alg k) 4 4).symm.injective
    ((output y x).symm.trans (hx.2.trans (hx'.2.symm.trans (output y x'))))

/-- The actual joint stalk layer at every possible fibre dimension
and ambient cohomological degree satisfies its quarter-scale row,
also when the four binary coordinates are conjugate. -/
theorem trilinear_nonoppositeFourierLayers (H : EtaleData) (twisted : Bool) (source : supportStatement H twisted)
    (b : ℕ) : ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 4) (T : Twists k 8 6 8) (ψ : AddChar k ℂ),SegreEndpointGeometry M →
      (∀ y,T.domain y=twoEndpointFiber M (front (n:=4) y) (back (m:=4) y)) →
      (∀ y x,T.D y x=segreEndpointCoefficients M (front (n:=4) y) x) →
      ψ≠1 → T.size b → (twisted=false → T.unit=1) → ∀ (e : Fin 5) (i : Fin 13),
      complexity (segreStalkLayer H T ψ e i) B ∧ codimAtLeast (segreStalkLayer H T ψ e i) (segreNonoppositeRow (segreLayerRow e i)).2 := by
  obtain ⟨B,p,applySource⟩ := source b
  refine ⟨B,p,?_⟩
  intro k _ _ large M T ψ geo domain output nt size unit e i
  obtain ⟨cx,localBound⟩ := applySource k large 8 6 8 T ψ nt size unit (segreTwists_finite M T domain output) e i
  let K := Alg k
  let E (y : Vec K 8) := {w : Vec K 8 | affineDim (T.domain y)=e.val ∧ H.rank T.family ψ (Fin.append y w) i≠0}
  let A (y : Vec K 8) := {w : Vec K 8 | H.rank T.family ψ (Fin.append y w) i≠0}
  have grade (y : Vec K 8) (hit : (E y).Nonempty) : affineDim (T.domain y)=e.val := hit.choose_spec.1
  have base (y : Vec K 8) (hit : (E y).Nonempty) : affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=e.val :=
    (congrArg affineDim (domain y)).symm.trans (grade y hit)
  have eqE (y : Vec K 8) (hit : (E y).Nonempty) : E y=A y := by ext w; simp [E,A,grade y hit]
  have ordinary (y : Vec K 8) (hit : (E y).Nonempty) : codimAtLeast (E y) (i.val-e.val) := by
    rw [eqE y hit]
    exact (localBound y (grade y hit)).1
  refine ⟨cx,?_⟩
  change codimAtLeast (joint E) _
  by_cases h₃ : e.val=3 ∧ i.val=6
  · have ee : e=3 := Fin.ext h₃.1
    have ii : i=6 := Fin.ext h₃.2
    subst e; subst i
    refine trilinear_topThree_jointCodim_of_base M geo.three geo.zero E cx base ordinary ?_
    intro y hit nz ind
    rw [eqE y hit]
    apply (localBound y (grade y hit)).2 rfl 4
    intro C top
    change 4≤finrank K (outputDirections (T.D y) C)
    rw [show T.D y=segreEndpointCoefficients M (front (n:=4) y) from funext (output y)]
    exact geo.spanThree _ _ nz ind (base y hit).ge C ((domain y) ▸ top)
  by_cases h₄ : e.val=4 ∧ i.val=8
  · have ee : e=4 := Fin.ext h₄.1
    have ii : i=8 := Fin.ext h₄.2
    subst e; subst i
    refine segreJointCost _ geo.four (by decide) (d:=5) (by decide) E cx (fun y hy ↦ (base y hy).ge) ?_
    intro y hit
    rw [eqE y hit]
    apply (localBound y (grade y hit)).2 rfl 5
    intro C top
    change 5≤finrank K (outputDirections (T.D y) C)
    rw [show T.D y=segreEndpointCoefficients M (front (n:=4) y) from funext (output y)]
    exact geo.spanFour _ _ (base y hit).ge C ((domain y) ▸ top)
  have cut := segreJointCost _ (segreBaseStratum M geo e) ((by decide : ∀ x : Fin 5,segreBaseCost x≤8) e)
    (d:=min 8 (i.val-e.val)) (min_le_left ..) E cx base
    (fun y hit ↦ codim_subset Set.Subset.rfl (ordinary y hit) (min_le_right ..))
  exact codim_subset Set.Subset.rfl cut (segreOrdinaryComparison e i h₃ h₄)

end DimensionGrowth
