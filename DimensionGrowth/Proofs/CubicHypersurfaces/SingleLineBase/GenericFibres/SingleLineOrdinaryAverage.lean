/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOriginalOpposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoMaskedAverage
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The ordinary `Claim.singleLineSmallFibers` correlation on the original number-field lattice,
with the two endpoints in the open selected at the large prime. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical SchwartzMap Topology
namespace DimensionGrowth

/-- A fixed nonopposite table on the effective quotient controls the
original masked correlations over all shifts outside its kernel. The
constant is uniform in both primes, the quotient, the open and the cubic. -/
theorem singleLine_ordinaryAverage_of_nonopposite {K : Type} [Field K] [NumberField K]
    (n f b d : ℕ) (hf : 4≤f) (room : f+4≤n) (T : List (ℝ × ℕ))
    (budget : ∀ a∈T,6*a.1-a.2≤5*((f+4:ℕ):ℝ)-16) (C D : ℝ) (cp : 0≤C) (one : 1≤D)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) :
    ∃ A ≥ (0:ℝ), ∃ B₀, ∀ B≥B₀,∀ (t : ℝ), 0<t → t^(finrank ℚ K)=B →
      let W := cutoffProduct (m:=n) basis u t
      (Function.support W).Finite →
      (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (D*B)) →
      ∀ (P J : Ideal (𝓞 K)), P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (ψ : AddChar k ℂ), ψ≠1 → ∀ (G : Poly k n)
        (E : Endpoint k (f+4) f 4) (L : Vec k n →ₗ[k] Vec k (f+4)) (U : Set (Vec (Alg k) n)),
        Function.Surjective L → G=linearPullback L E.F →
        (∃ li : LinearIndependent (Alg k) E.H,let M := endpointNormalForms E li
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
        (∀ x,geomGrid U x ↔ geomGrid E.openSet (L x)) → complexity Uᶜ d → codimAtLeast Uᶜ 2 →
        rows (fun z ↦ if front z=0 then 0 else E.original ψ (front z) (back z) true) T b C →
        let O := {y | geomGrid U y}
        let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk J) ∘ x
        ∀ a : Vec (𝓞 K) n →₀ ℝ, (∀ x,a x=W x*(centered G O (red x)).re) →
        ∀ H : Finset (Vec (𝓞 K) n), (H:Set _)⊆shiftPool (K:=K) n P (D*B) →
          (∀ h∈H,L (red h)≠0) →
          (∑ h∈H,|finiteShiftPair a a h|)/(B^(1/5:ℝ))^n ≤ A*B^((n:ℝ)-16/5) := by
  let s := f+4
  let Q := quotientFrequencyTable (n-s) (oppositeRankTable s singleLineOppositeCost)
  let R := quotientFrequencyTable (n-s) T
  obtain ⟨v,_,oppBudget,opposite⟩ := singleLine_quotientOppositeRows n f hf room
  obtain ⟨e,lift⟩ := scalarPiece_nonzeroQuotientRows s n b
  let M := max D (C+2)
  have mo : 1≤M := one.trans (le_max_left ..)
  obtain ⟨A,ap,average⟩ := codimTwo_maskedCorrelationAverage
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) K n d (e+v) (by omega)
    (R++Q) basis u w hw M mo
  have combined a (mem : a∈R++Q) : (1+(1:ℝ)/5)*a.1-(1/5)*a.2≤(n:ℝ)-3-1/5 := by
    rcases List.mem_append.mp mem with h|h
    · exact quotientFrequency_fifthExponent room T budget a h
    · linarith [oppBudget a h]
  obtain ⟨B₁,late⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop ((2:ℝ)^finrank ℚ K*M)).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((3:ℝ)^finrank ℚ K))
  refine ⟨A,ap,max (max 2 ((2:ℝ)^finrank ℚ K*M+1)) B₁,?_⟩
  intro B high t ht vol W finite outer P J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ ψ nt G E L U onto eq shape mask cx cod nonopp O red a values H pool away
  obtain ⟨⟨two,width⟩,threshold⟩ := max_le_iff.mp high |>.imp_left max_le_iff.mp
  obtain ⟨wide,large⟩ := late B threshold
  have bp : 0<B := by linarith
  have char : 3<ringChar k := shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker
  have diameter : (2:ℝ)^finrank ℚ K*(M*B)<J.absNorm := calc
    _ = ((2:ℝ)^finrank ℚ K*M)*B := (mul_assoc ..).symm
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right wide bp
    _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne']; norm_num
    _ ≤ _ := big.2.2.1
  have widen {x : K} (h : integralWidth x (D*B)) : integralWidth x (M*B) :=
    ⟨h.1,fun p ↦ (h.2 p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩
  have preimage : O=L ⁻¹' {y | geomGrid E.openSet y} := Set.ext mask
  have openEq : {y | ¬geomGrid Uᶜ y}=O := by ext; simp [O,geomGrid]
  let V (z : Vec k (n+n)) := if L (front z)=0 then 0 else
    scalarPiece ψ G O (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  let V' (z : Vec k (n+n)) := if L (front z)=0 then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)
  have first : rows V R e C := by
    simp only [original_pair_scalarPiece] at nonopp
    dsimp only [V]
    rw [preimage,eq]
    exact lift k L onto ψ nt E.F _ (fun _ _ a r ↦ a*r*(a+r)≠0) C T cp nonopp
  obtain ⟨li,model⟩ := shape
  have second : rows V' Q v 2 :=
    opposite k ψ char nt E.F G L onto eq
      (IsHomogeneous.of_map (algebraMap k (Alg k)).injective (endpoint_geometricHomogeneous E))
      ⟨endpointNormalForms E li,⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩,model⟩
  obtain ⟨Z,sets,cover⟩ := rows_add cp (by norm_num) first second
  have joined : rows (fun z ↦ V z+V' z) (R++Q) (e+v) M := by
    refine ⟨Z,sets,?_⟩
    intro z
    obtain ⟨r,hr,inside,amp⟩ := cover z
    exact ⟨r,hr,inside,amp.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  obtain ⟨g,rep,identity⟩ := finiteCutoffCorrelation basis u w (fun z ↦ (hw z).1) J
    (fun y ↦ (centered G O y).re) t ht finite
  have same : g=a := Finsupp.ext fun x ↦ (rep x).trans (values x).symm
  subst g
  have phys (h : Vec (𝓞 K) n) : (finiteShiftPair a a h:ℂ) = ∑' x : Vec (𝓞 K) n,
      shiftProduct basis w t ht h x*(centered G O (red x+red h)*centered G O (red x)) := by
    simpa only [red,finiteShiftPair,shiftProduct,Function.comp_def,centered_ofReal_re] using identity h
  have bound := average (1/5) (by norm_num) (by norm_num) combined B t ht two (by linarith) vol finite
    (fun x hx i ↦ widen (outer x hx i)) P J
    (by simpa only [show 1-(1:ℝ)/5=4/5 by norm_num] using small)
    (by simpa only [show 1+(1:ℝ)/5=6/5 by norm_num] using big) apart diameter ψ nt G Uᶜ cx cod
  rw [openEq] at bound
  have finalBound := bound a H (fun h hh i ↦ ⟨(pool hh).1 i,widen ⟨(pool hh).2.1 i,(pool hh).2.2 i⟩⟩)
    (fun h _ ↦ phys h) _ joined (fun h hh l ↦ by
      change _ ≤ ‖V (Fin.append (red h) l)+V' (Fin.append (red h) l)‖
      simp only [V,V',show front (Fin.append (red h) l)=red h from funext (Fin.append_left (red h) l),
        show back (Fin.append (red h) l)=l from funext (Fin.append_right (red h) l),away h hh,ite_false]
      exact le_rfl)
  simpa only [show (n:ℝ)-3-1/5=n-16/5 by ring] using finalBound

end DimensionGrowth
