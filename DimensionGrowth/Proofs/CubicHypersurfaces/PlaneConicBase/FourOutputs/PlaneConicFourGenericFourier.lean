/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRetainedStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointGeometricLayers
import all DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointNonoppositeFourier
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The `Claim.fourierSupport` stalk ranks for the four-output conic on the original
marked open. The two endpoint tests and the original additive
character are retained through the Fourier family. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K] [IsAlgClosed K]

private theorem topThree_joint {b c : ℕ} (L : Vec K 8 → Set (Vec K 8)) (cx : complexity (joint L) b)
    (V W : Set (Vec K 8)) (cw : complexity W c) (dv : codimAtLeast V 2) (dw : codimAtLeast W 3)
    (base : ∀ z,(L z).Nonempty → z∈V) (ordinary : ∀ z,(L z).Nonempty → codimAtLeast (L z) 3)
    (top : ∀ z,(L z).Nonempty → z∉W → codimAtLeast (L z) 4) :
    codimAtLeast (joint L) 6 := by
  obtain ⟨_,comp⟩ := constructibleComplement_bound 8 c
  have inside : dimAtMost (joint L∩(front (n:=8) ⁻¹' W)) 10 :=
    segreJointCut (a:=5) (d:=5) L cx W W cw (segreDim_of_codim dw)
      (fun _ _ h ↦ h) (fun z hit _ ↦ segreDim_of_codim (ordinary z hit))
  have outside : dimAtMost (joint L∩(front (n:=8) ⁻¹' Wᶜ)) 10 :=
    segreJointCut (a:=6) (d:=4) L cx Wᶜ V (comp K W cw) (segreDim_of_codim dv)
      (fun z hit _ ↦ base z hit) (fun z hit off ↦ segreDim_of_codim (top z hit off))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset ?_ (dimAtMost_union inside outside))⟩
  intro z hz
  by_cases inW : front (n:=8) z∈W
  · exact Or.inl ⟨hz,inW⟩
  · exact Or.inr ⟨hz,inW⟩

/-- Fibre dimension, cohomological degree and joint codimension. -/
def genericFourierRow : Fin 7 → ℕ × ℕ × ℕ :=
  ![(2,4,2),(3,4,2),(3,5,4),(3,6,6),(4,6,6),(4,7,9),(4,8,11)]

/-- The seven `Claim.fourierSupport` rows follow from the original masked dimension and
top-direction bounds for either projected conic model. -/
theorem fourierLayers_of_retainedStrata (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (n b : ℕ) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
    ∀ (E : Endpoint k n 4 4) (ind : LinearIndependent (Alg k) E.H) (c : ℕ),
      complexity E.openSet b → RetainedStrata E ind c →
      let M := endpointNormalForms E ind
      (∀ p v,dimAtMost (LinePoint.retained E.normalOpen p (twoEndpointFiber M p v)) 4) ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ j,
        let r := genericFourierRow j
        let S := LinePoint.geometricDegreeSupport H M E ψ r.1 r.2.1
        complexity S B ∧ codimAtLeast S r.2.2 := by
  obtain ⟨B,p₀,cost⟩ := LinePoint.geometricFourier_layerCosts H fourier fibre n 4 b
  refine ⟨B,p₀,?_⟩
  intro k _ _ _ high E ind c size strata M
  obtain ⟨V,W,U,_,cW,_,dV,dW,dU,geometry⟩ := strata
  refine ⟨fun p v ↦ (geometry p v).1,?_⟩
  intro ψ nt i
  let K := Alg k
  let D (z : Vec K (4+4)) := (LinePoint.retainedPhase M E z 0).domain 0
  let L (e i : ℕ) (z : Vec K (4+4)) :=
    {w : Vec K (4+4) | affineDim (D z)=e ∧ H.rank (LinePoint.retainedPhase M E z w) ψ 0 i≠0}
  have geom (z : Vec K (4+4)) := geometry (front (n:=4) z) (back (m:=4) z)
  have coordinates (z : Vec K (4+4)) : Fin.append (front (n:=4) z) (back (m:=4) z)=z := Fin.append_castAdd_natAdd
  have grade (e i : ℕ) (z : Vec K (4+4)) (hit : (L e i z).Nonempty) : affineDim (D z)=e := hit.choose_spec.1
  have equal (e i : ℕ) (z : Vec K (4+4)) (hit : (L e i z).Nonempty) :
      L e i z={w | H.rank (LinePoint.retainedPhase M E z w) ψ 0 i≠0} := by
    ext w
    exact and_iff_right (grade e i z hit)
  have complex (e i : ℕ) : complexity (joint (L e i)) B := (cost k high M E size ψ nt e i).1
  have ordinary (e i : ℕ) (z : Vec K (4+4)) (hit : (L e i z).Nonempty) :
      codimAtLeast (L e i z) (i-e) :=
    (equal e i z hit).symm ▸ ((cost k high M E size ψ nt e i).2 z (grade e i z hit)).1
  have top (e z) (hit : (L e (2*e) z).Nonempty) (s : ℕ)
      (directions : ∀ C,topComponent (D z) C e →
        s≤finrank K (outputDirections (LinePoint.pairCoefficients M (front (n:=4) z)) C)) :
      codimAtLeast (L e (2*e) z) s :=
    (equal e (2*e) z hit).symm ▸
      ((cost k high M E size ψ nt e (2*e)).2 z (grade e (2*e) z hit)).2 rfl s directions
  have three (z : Vec K (4+4)) (ed : affineDim (D z)=3) : z∈V := by
    by_contra outside
    exact (by decide : ¬(3:WithBot ℕ∞)≤2)
      (ed ▸ affineDim_le_of_dimAtMost ((geom z).2.1 (fun h ↦ outside (coordinates z ▸ h))))
  have four (z : Vec K (4+4)) (ed : affineDim (D z)=4) : z∈U := by
    by_contra outside
    exact (by decide : ¬(4:WithBot ℕ∞)≤3)
      (ed ▸ affineDim_le_of_dimAtMost ((geom z).2.2.1 (fun h ↦ outside (coordinates z ▸ h))))
  have base3 (i : ℕ) : codimAtLeast {z | (L 3 i z).Nonempty} 2 :=
    codim_subset (fun z h ↦ three z (grade 3 i z h)) dV le_rfl
  have base4 (i : ℕ) : codimAtLeast {z | (L 4 i z).Nonempty} 6 :=
    codim_subset (fun z h ↦ four z (grade 4 i z h)) dU le_rfl
  have ignoreBase (e i : ℕ) : codimAtLeast {z | (L e i z).Nonempty} 0 :=
    Or.inr ⟨Nat.zero_le _,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩
  have cut (e i a d : ℕ) (ha : a≤8) (hd : d≤8) (base : codimAtLeast {z | (L e i z).Nonempty} a)
      (fibre : ∀ z,(L e i z).Nonempty → codimAtLeast (L e i z) d) :
      codimAtLeast (joint (L e i)) (a+d) := LinePoint.jointCost _ (complex e i) base ha hd fibre
  fin_cases i
  · exact ⟨complex 2 4,cut 2 4 0 2 (by decide) (by decide) (ignoreBase 2 4) (ordinary 2 4)⟩
  · exact ⟨complex 3 4,cut 3 4 2 0 (by decide) (by decide) (base3 4)
      (fun z h ↦ codim_subset Set.Subset.rfl (ordinary 3 4 z h) (by decide))⟩
  · exact ⟨complex 3 5,cut 3 5 2 2 (by decide) (by decide) (base3 5) (ordinary 3 5)⟩
  · exact ⟨complex 3 6,topThree_joint (L 3 6) (complex 3 6) V W cW dV dW
      (fun z h ↦ three z (grade 3 6 z h)) (ordinary 3 6)
      (fun z h off ↦ top 3 z h 4 ((geom z).2.2.2.1 (fun h ↦ off (coordinates z ▸ h)) (grade 3 6 z h)))⟩
  · exact ⟨complex 4 6,cut 4 6 6 0 (by decide) (by decide) (base4 6)
      (fun z h ↦ codim_subset Set.Subset.rfl (ordinary 4 6 z h) (by decide))⟩
  · exact ⟨complex 4 7,cut 4 7 6 3 (by decide) (by decide) (base4 7) (ordinary 4 7)⟩
  · exact ⟨complex 4 8,cut 4 8 6 5 (by decide) (by decide) (base4 8)
      (fun z h ↦ top 4 z h 5 ((geom z).2.2.2.2 (grade 4 8 z h)))⟩

/-- Each stratum uses the actual four normal displacement coordinates,
four output frequencies and eight remaining twist frequencies. -/
theorem genericFourierLayers (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (n b : ℕ) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],p₀<ringChar k →
    ∀ (E : Endpoint k n 4 4) (ind : LinearIndependent (Alg k) E.H)
      (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4)
      (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4) (A : Mat (Alg k) 3)
      (N : Matrix (Fin 4) (Fin 5) (Alg k)),A.IsSymm → 1≤A.rank →
      Function.Injective J → (∀ i,∃ t : Alg k,∀ x,eval (J x) (E.H i)=t*quad A x) →
      Function.Injective Nᵀ.mulVecLin → conicAxis N≠0 →
      (∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x)) →
      (∀ x,(e.symm x) 0=0 ↔ x∈J.range) → (∀ x∈E.normalOpen,(e.symm x) 0≠0) →
      complexity E.openSet b →
      let M := endpointNormalForms E ind
      M.genericallyFinite →
      (∀ p v,dimAtMost (LinePoint.retained E.normalOpen p (twoEndpointFiber M p v)) 4) ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ j,
        let r := genericFourierRow j
        let S := LinePoint.geometricDegreeSupport H M E ψ r.1 r.2.1
        complexity S B ∧ codimAtLeast S r.2.2 := by
  obtain ⟨B,p₀,rows⟩ := fourierLayers_of_retainedStrata H fourier fibre n b
  obtain ⟨c,geometry⟩ := genericRetainedGeometry n b
  refine ⟨B,p₀,?_⟩
  intro k _ _ _ high E ind e J A N sym rank inj restriction onto live outputs plane marked size M gen
  exact rows k high E ind c size
    (geometry k E ind e J A N sym rank inj restriction onto live outputs plane marked size gen)

end DimensionGrowth.PlaneConicFour
