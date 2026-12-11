/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneTopFrequencies
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! All nonopposite Fourier degree supports of the four-output exceptional
model. The endpoint domain may have further constructible deletions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric

/-- Degree six at fibre dimension three costs six joint conditions:
two plus four, or three plus three on the codimension-three base locus. -/
private theorem topJoint {k : Type} [Field k] [IsAlgClosed k] (G : Poly k 4) (hom : G.IsHomogeneous 3)
    {b : ℕ} (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (land : ∀ y,(E y).Nonempty → 3≤affineDim {q∈twoEndpointFiber (normal G hom) (front (n:=4) y) (back (m:=4) y) |
      front (n:=2) q 1≠0 ∧ (front (n:=2) q+front (n:=4) y) 1≠0})
    (ordinary : ∀ y,(E y).Nonempty → codimAtLeast (E y) 3)
    (extra : ∀ y,(E y).Nonempty → (y∉badBase G hom) → codimAtLeast (E y) 4) :
    codimAtLeast (joint E) 6 := by
  let M := normal G hom
  let B := largeFibreLocus (m:=8) (n:=8) (joint E) 4
  have read (y : Vec k 8) : y∈B ↔ ¬dimAtMost (E y) (4:ℕ) := by
    have eq : {w | Fin.append y w∈joint E}=E y := by ext w;simp [joint,-Fin.natAdd_eq_addNat]
    change (¬dimAtMost _ (4:ℕ)) ↔ _
    rw [eq]
  obtain ⟨c,size⟩ := largeFibreLocus_complexity 8 8 b 4
  have sc : complexity B c := size k _ cx
  obtain ⟨d,cc⟩ := constructibleComplement_bound 8 c
  have first := segreJointCut (a:=6) (d:=4) E cx Bᶜ _ (cc k B sc)
    (segreDim_of_codim (masked_fibre_dimensions G hom).2) (fun y hit _ ↦ land y hit)
    (fun y _ out ↦ by_contra fun h ↦ out ((read y).mpr h))
  have second := segreJointCut (a:=5) (d:=5) E cx B _ sc (segreDim_of_codim (badBase_codim G hom))
    (fun y hit inside ↦ by
      by_contra prop
      apply (read y).mp inside
      exact segreDim_of_codim (extra y hit prop))
    (fun y hit _ ↦ segreDim_of_codim (ordinary y hit))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=10) (dimAtMost_subset ?_ (dimAtMost_union first second))⟩
  intro z hz
  by_cases h : front (n:=8) z∈B
  · exact Or.inr ⟨hz,h⟩
  · exact Or.inl ⟨hz,h⟩

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Joint codimension from the support on each original frequency fibre.
This also applies after fixing geometric coefficients in a larger base. -/
theorem jointDegreeLayer {G : Poly k 4} (hom : G.IsHomogeneous 3) (e : Fin 4) (i : Fin 13)
    (E : Vec k 8 → Set (Vec k 8)) {b : ℕ} (cx : complexity (joint E) b)
    (land : ∀ y,(E y).Nonempty → (e.val:WithBot ℕ∞) ≤ affineDim
      {q∈twoEndpointFiber (normal G hom) (front (n:=4) y) (back (m:=4) y) |
        front (n:=2) q 1≠0 ∧ (front (n:=2) q+front (n:=4) y) 1≠0})
    (ordinary : ∀ y,(E y).Nonempty → codimAtLeast (E y) (i.val-e.val))
    (extra : e.val=3 → i.val=6 → ∀ y,(E y).Nonempty →
      (y∉badBase G hom) → codimAtLeast (E y) 4) :
    codimAtLeast (joint E) (segreNonoppositeRow (segreLayerRow e.castSucc i)).2 := by
  by_cases high : e.val=3 ∧ i.val=6
  · obtain rfl : e=3 := Fin.ext high.1
    obtain rfl : i=6 := Fin.ext high.2
    exact topJoint G hom E cx land ordinary (extra rfl rfl)
  have base : codimAtLeast {y : Vec k 8 | (E y).Nonempty} (segreBaseCost e.castSucc) := by
    by_cases three : e.val=3
    · obtain rfl : e=3 := Fin.ext three
      exact codim_subset (fun y hit ↦ land y hit) (masked_fibre_dimensions G hom).2 le_rfl
    have zero : segreBaseCost e.castSucc=0 := by fin_cases e <;> first | rfl | contradiction
    rw [zero];exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 8)⟩
  have cut := segreJointCost _ base ((by decide : ∀ e : Fin 4,segreBaseCost e.castSucc≤8) e)
    (d:=min 8 (i.val-e.val)) (min_le_left ..) E cx (fun _ h ↦ h)
    (fun y hit ↦ codim_subset Set.Subset.rfl (ordinary y hit) (min_le_right ..))
  exact codim_subset Set.Subset.rfl cut (segreOrdinaryComparison e.castSucc i high (by
    change ¬(e.val=4 ∧ _);have := e.isLt;omega))

/-- Every fibre dimension and every ambient cohomological degree on the mixed rank-one quadric
gives one of the first four quarter-scale rows. The sole source hypothesis
is the stated Fourier support theorem on the same realization. -/
theorem nonoppositeFourierLayers (H : EtaleData) (twisted : Bool) (source : supportStatement H twisted)
    (b : ℕ) : ∃ B p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k →
    ∀ (G : Poly (Alg k) 4) (hom : G.IsHomogeneous 3) (T : Twists k 8 6 8) (ψ : AddChar k ℂ),
    (∀ y,∀ q∈T.domain y,q∈twoEndpointFiber (normal G hom) (front (n:=4) y) (back (m:=4) y) ∧
      front (n:=2) q 1≠0 ∧ (front (n:=2) q+front (n:=4) y) 1≠0) →
    (∀ y q,T.D y q=segreEndpointCoefficients (normal G hom) (front (n:=4) y) q) →
    ψ≠1 → T.size b → (twisted=false → T.unit=1) → ∀ (e : Fin 4) (i : Fin 13),
    complexity (segreStalkLayer H T ψ e i) B ∧
      codimAtLeast (segreStalkLayer H T ψ e i) (segreNonoppositeRow (segreLayerRow e.castSucc i)).2 := by
  obtain ⟨B,p,estimate⟩ := source b
  refine ⟨B,p,?_⟩
  intro k _ _ _ _ large G hom T ψ domain output nt size unit e i
  let K := Alg k
  let M := normal G hom
  have finite : T.finiteFibres := by
    intro y w
    apply Set.Subsingleton.finite
    intro q h q' h'
    apply twoEndpointFiber_injOn M _ _ (domain y q h.1).1 (domain y q' h'.1).1
    exact (splitEndpointCoordinates K 4 4).symm.injective
      ((output y q).symm.trans (h.2.trans (h'.2.symm.trans (output y q'))))
  obtain ⟨cx,localBounds⟩ := estimate k large 8 6 8 T ψ nt size unit finite e i
  let E (y : Vec K 8) := {w : Vec K 8 | affineDim (T.domain y)=e.val ∧ H.rank T.family ψ (Fin.append y w) i≠0}
  have grade (y) (hit : (E y).Nonempty) : affineDim (T.domain y)=e.val := hit.choose_spec.1
  have eqE (y) (hit : (E y).Nonempty) : E y={w | H.rank T.family ψ (Fin.append y w) i≠0} := by
    ext w;exact and_iff_right (grade y hit)
  have ordinary (y) (hit : (E y).Nonempty) : codimAtLeast (E y) (i.val-e.val) := by
    rw [eqE y hit];exact (localBounds y (grade y hit)).1
  have land (y) (hit : (E y).Nonempty) : (e.val:WithBot ℕ∞)≤affineDim {q∈twoEndpointFiber M (front (n:=4) y) (back (m:=4) y) |
      front (n:=2) q 1≠0 ∧ (front (n:=2) q+front (n:=4) y) 1≠0} :=
    (grade y hit).symm.le.trans (affineDim_mono fun q h ↦ domain y q h)
  refine ⟨cx,?_⟩
  change codimAtLeast (joint E) _
  apply jointDegreeLayer hom e i E cx land ordinary
  intro e3 i6 y hit indep
  obtain rfl : e=3 := Fin.ext e3
  obtain rfl : i=6 := Fin.ext i6
  rw [eqE y hit]
  apply (localBounds y (grade y hit)).2 rfl 4
  intro C top
  change 4≤finrank K (outputDirections (T.D y) C)
  rw [funext (output y)]
  have splitY : Fin.append (front (m:=4) (n:=4) y) (back (m:=4) (n:=4) y)=y := Fin.append_castAdd_natAdd
  exact (masked_topDirections G hom (NeZero.ne _) (front (m:=4) (n:=4) y) (back (m:=4) (n:=4) y) (T.domain y) ⟨_,T.baseFibre_complexity size y⟩
    (fun q h ↦ ⟨(domain y q h).1,(domain y q h).2.1⟩) (grade y hit) C top).2 ((congrArg (fun z : Vec (Alg k) 8 ↦ z∉badBase G hom) splitY).mpr indep)

end DimensionGrowth.SingleLineRankOneQuadric
