/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointNonoppositeGeometry
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Uniform Fourier support on all nonzero-endpoint pieces of the count with a base line and isolated points
in the original parameter and twist blocks. At fibre dimension four the
three rows through degree six, seven and eight pay f+3, f+6 and f+8. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.LinePoint

def baseCost (f : ℕ) (e : Fin 5) := (![0,0,f-4,f-1,f+3] : Fin 5 → ℕ) e

def twistCost (e : Fin 5) (i : ℕ) : ℕ :=
  if e = 4 then (if 8 ≤ i then 5 else if i = 7 then 3 else 0) else if e = 3 then min 3 (i-3) else 0

def degreeRow (f : ℕ) (e : Fin 5) (i : ℕ) : ℝ × ℕ :=
  ((f:ℝ)-2+(min (2*e.val) i:ℕ)/2,baseCost f e+twistCost e i)

theorem degreeRow_fifth (f : ℕ) (five : 5≤f) (six : f≤6) (e : Fin 5) (i : Fin 13) :
    6*(degreeRow f e i).1-(degreeRow f e i).2≤5*f+4 := by
  interval_cases f <;> fin_cases e <;> fin_cases i <;> norm_num [degreeRow,baseCost,twistCost]

private theorem jointCost {k : Type} [Field k] [IsAlgClosed k] {m n b j d : ℕ}
    (E : Vec k m → Set (Vec k n)) (cx : complexity (joint E) b) (base : codimAtLeast {z | (E z).Nonempty} j)
    (cap : j≤m) (capD : d≤n) (cut : ∀ z,(E z).Nonempty → codimAtLeast (E z) d) : codimAtLeast (joint E) (j+d) := by
  have bound := incidence_dimension_over_head (a:=m-j) (d:=n-d) (joint E) cx _ (segreDim_of_codim base)
    (fun z hz ↦ ⟨back (m:=m) z,hz⟩) (fun z ↦ by
      have eq : {w | Fin.append z w∈joint E}=E z := by ext w;simp [joint,-Fin.natAdd_eq_addNat]
      rw [eq]
      rcases (E z).eq_empty_or_nonempty with empty|hit
      · exact Or.inl empty
      · exact segreDim_of_codim (cut z hit))
  refine Or.inr ⟨by omega,?_⟩
  simpa only [show m-j+(n-d)=m+n-(j+d) by omega] using affineDim_le_of_dimAtMost (d:=m-j+(n-d)) bound

def degreeSupport {k : Type} [Field k] [Fintype k] {f : ℕ} (H : EtaleData)
    (T : Twists k (4+f) 6 (f+4)) (ψ : AddChar k ℂ) (e i : ℕ) :=
  joint (fun y ↦ {w | affineDim (T.domain y)=e ∧ H.rank T.family ψ (Fin.append y w) i≠0})

/-- A Fourier layer after freezing any geometric presentation. The
geometric assumptions on the shape and the actual domain are identical
for every layer and for every further deletion. -/
theorem jointDegreeSupport_of_small {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}
    (rows : Claim.fourNormalRows) (M : NormalForms k 4 f) (four : 4≤f) (levels : ∀ y≠0,affineDim (M.fiber y)≤1) (gen : M.genericallyFinite)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite)
    (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) (e : Fin 5) (i : ℕ)
    (D : Vec k (4+f) → Set (Vec k 6)) (E : Vec k (4+f) → Set (Vec k (f+4))) {b : ℕ}
    (bounded : complexity (joint E) b) (domain : ∀ z,D z⊆pairedDomain M O (front z) (back z))
    (grade : ∀ z,(E z).Nonempty → affineDim (D z)=e.val)
    (ordinary : ∀ z,(E z).Nonempty → codimAtLeast (E z) (i-e.val))
    (full : i=2*e.val → ∀ z,(E z).Nonempty → (∀ C,topComponent (D z) C e.val →
      5≤finrank k (outputDirections (pairCoefficients M (front (n:=f) z)) C)) → codimAtLeast (E z) 5) :
    codimAtLeast (joint E) (baseCost f e+twistCost e i) := by
  have geometry := fourfoldGeometry_of_small M levels U two line fin O off
  have lower := ordinaryGeometry_of_small rows M four levels gen U fin O off
  have land (z) (hit : (E z).Nonempty) : (e.val:WithBot ℕ∞)≤affineDim (pairedDomain M O (front z) (back z)) :=
    (grade z hit).symm.le.trans (affineDim_mono (domain z))
  have zero : codimAtLeast {z | (E z).Nonempty} 0 :=
    Or.inr ⟨by omega,(affineDim_mono (Set.subset_univ _)).trans_eq (by simpa using affineDim_univ (k:=k) (4+f))⟩
  have base : codimAtLeast {z | (E z).Nonempty} (baseCost f e) := by
    fin_cases e
    · exact zero
    · exact zero
    · exact codim_subset (fun z h ↦ land z h) lower.1 le_rfl
    · exact codim_subset (fun z h ↦ land z h) lower.2 le_rfl
    · exact codim_subset (fun z h ↦ land z h) geometry.2.1 le_rfl
  apply jointCost E bounded base (by fin_cases e <;> simp [baseCost] <;> omega)
    (by unfold twistCost;split_ifs <;> omega)
  intro z hit
  by_cases top : e=4 ∧ i=8
  · obtain ⟨rfl,rfl⟩ := top
    exact full rfl z hit (fun C h ↦ geometry.2.2 _ _ _ C (domain z) h)
  apply codim_subset Set.Subset.rfl (ordinary z hit)
  unfold twistCost
  split_ifs with e4 i8 i7 e3 <;> simp_all
  omega

/-- The fixed system supplies the small-fibre bound at five or more outputs. -/
theorem jointDegreeSupport {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}
    (rows : Claim.fourNormalRows) (M : NormalForms k 4 f) (many : 5≤f) (gen : M.genericallyFinite)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite) (pts : (M.base \ linearPoints U).Nonempty)
    (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) (e : Fin 5) (i : ℕ)
    (D : Vec k (4+f) → Set (Vec k 6)) (E : Vec k (4+f) → Set (Vec k (f+4))) {b : ℕ}
    (bounded : complexity (joint E) b) (domain : ∀ z,D z⊆pairedDomain M O (front z) (back z))
    (grade : ∀ z,(E z).Nonempty → affineDim (D z)=e.val)
    (ordinary : ∀ z,(E z).Nonempty → codimAtLeast (E z) (i-e.val))
    (full : i=2*e.val → ∀ z,(E z).Nonempty → (∀ C,topComponent (D z) C e.val →
      5≤finrank k (outputDirections (pairCoefficients M (front (n:=f) z)) C)) → codimAtLeast (E z) 5) :
    codimAtLeast (joint E) (baseCost f e+twistCost e i) := 
  jointDegreeSupport_of_small rows M (by omega) (smallFibres M many ⟨U,two,line,fin,pts⟩) gen U two line fin O off e i D E bounded domain grade ordinary full

/-- With the Fourier theorem on the stated realization, the original
paired endpoint coefficient map gives all nonopposite stalk supports on
the two-nonzero-output open, for every nontrivial additive character. -/
theorem nonoppositeFourierLayers (H : EtaleData) (rows : Claim.fourNormalRows) (twisted : Bool)
    (source : supportStatement H twisted) (b : ℕ) : ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],
    p₀<ringChar k → ∀ (f : ℕ),5≤f → ∀ (M : NormalForms (Alg k) 4 f),M.genericallyFinite →
    ∀ (U : Submodule (Alg k) (Vec (Alg k) 4)),finrank (Alg k) U=2 → linearPoints U⊆M.base →
    (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → ∀ (O : Set (Vec (Alg k) 4)),(∀ x∈O,x∉U) →
    ∀ (T : Twists k (4+f) 6 (f+4)) (ψ : AddChar k ℂ),
    (∀ y,T.domain y⊆retained O (front (n:=f) y) (twoEndpointFiber M (front y) (back y))) →
    (∀ y,T.D y=pairCoefficients M (front (n:=f) y)) → ψ≠1 → T.size b → (twisted=false → T.unit=1) →
    ∀ (e : Fin 5) (i : ℕ),complexity (degreeSupport H T ψ e i) B ∧
      codimAtLeast (degreeSupport H T ψ e i) (degreeRow f e i).2 := by
  obtain ⟨B,p,estimate⟩ := source b
  refine ⟨B,p,?_⟩
  intro k _ _ _ large f many M gen U two line fin pts O off T ψ domain output nt size unit e i
  have finite : T.finiteFibres := by
    intro y w
    apply Set.Subsingleton.finite
    intro x hx x' hx'
    apply twoEndpointFiber_injOn M _ _ (domain y hx.1).1 (domain y hx'.1).1
    apply (splitEndpointCoordinates (Alg k) f 4).symm.injective
    change pairCoefficients M (front (n:=f) y) x=pairCoefficients M (front (n:=f) y) x'
    rw [←output y];exact hx.2.trans hx'.2.symm
  obtain ⟨cx,use⟩ := estimate k large _ _ _ T ψ nt size unit finite e i
  let E (y : Vec (Alg k) (4+f)) := {w : Vec (Alg k) (f+4) | affineDim (T.domain y)=e.val ∧ H.rank T.family ψ (Fin.append y w) i≠0}
  have grade (z) (hit : (E z).Nonempty) : affineDim (T.domain z)=e.val := hit.choose_spec.1
  have eq (z) (hit : (E z).Nonempty) : E z={w | H.rank T.family ψ (Fin.append z w) i≠0} := by
    ext w;exact and_iff_right (grade z hit)
  refine ⟨cx,jointDegreeSupport rows M many gen U two line fin pts O off e i T.domain E cx ?_ grade
    (fun z hit ↦ (eq z hit) ▸ (use z (grade z hit)).1) ?_⟩
  · intro z x hx
    obtain ⟨q,test⟩ := domain z hx
    exact ⟨⟨q.1,q.2.2.2⟩,test⟩
  intro high z hit dirs
  rw [eq z hit]
  apply (use z (grade z hit)).2 high 5
  intro C top
  change 5≤finrank (Alg k) (outputDirections (T.D z) C)
  rw [output z]
  exact dirs C top

end DimensionGrowth.LinePoint
