/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedBlockPrincipalPiece

/-! Filtering the full closed-point polynomials of a system with pure
graded blocks supplies the original `Claim.detectTopWeight` piece. The blocks of the required
weight and the extension-field traces are both determined in the proof. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι
variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] {p n b : ℕ} (I : Ideal (Poly K p)) (g : Poly K p)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g (a)).val
local notation "closedAt" fieldArg:arg a:arg => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=(fieldArg)) (a)

variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]

variable (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))] [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
    (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))))
    (a₀ : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {l : ℕ} (basis : Module.Basis (Fin l) ℚ_[2] E)
    {T : Type} [Fintype T] (r : T → ℕ)
    (ρ : (t : T) → EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep basis (ρ t))) (pos : ∀ t, 0 < r t) (e : E →+* ℂ)
local notation "Fr" y:arg => geometricFrobeniusFamily (f) x (y)
local notation "Z" t:arg y:arg => (((ρ t) (Fr y)).val.charpoly.map e).roots
local notation "W" u:arg v:arg => kroneckerRepresentation (contragredient (ρ u)) (ρ v)
local notation "mark" => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=K) a₀

include odd desc size nt pos ct a₀ in
/-- An unfiltered closed-point polynomial which splits into continuous
pure graded factors in one finite coefficient field gives the complete
highest-weight piece in every smooth affine dimension. At the chosen
embedding the prescribed integer i selects the contributing blocks. -/
theorem arithmeticSeed_gradedPrincipalPiece (P : closedPoints (X) → Polynomial E)
    (pol : ∀ y, P y = ∏ t : T, ((ρ t) (Fr y)).val.charpoly)
    (pure : ∀ t (θ : E →+* ℂ), (∀ c, θ (algebraMap ℚ_[2] E c) = e (algebraMap ℚ_[2] E c)) →
      ∃ w : ℤ, ∀ y z, (((ρ t) (Fr y)).val.charpoly.map θ).IsRoot z →
        ‖z‖ = (((Fintype.card K : ℝ)^((w:ℝ)/2))^residueDegree (f) y.val))
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          ((P (closedAt L a)).map e).roots.filter (fun z ↦
            ‖z‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) (closedAt L a).val)) :
    TopWeightPiece (H) A ψ i d (S) := by
  classical
  choose β norm using (fun t : T ↦ pure t e (fun _ ↦ rfl))
  let T' := ↥(Finset.univ.filter fun t : T ↦ β t = (i:ℤ))
  have chosen (t : T') : β t.val = (i:ℤ) := (Finset.mem_filter.mp t.property).2
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=K)
  apply arithmeticSeed_markedBlockPrincipalPiece raw ι I g A ψ odd desc size nt i d x a₀ E basis
    (fun t : T' ↦ r t.val) (fun t ↦ ρ t.val) (fun t ↦ ct t.val) (fun t ↦ pos t.val) e
  · intro t θ hθ
    obtain ⟨w,hw⟩ := pure t.val θ hθ
    exact ⟨_,Real.rpow_pos_of_pos (lt_trans zero_lt_one hq) _,hw⟩
  · refine ⟨_,Real.rpow_pos_of_pos (lt_trans zero_lt_one hq) ((i:ℝ)/2),fun t z hz ↦ ?_⟩
    have degree := principalParameter_rationalPoint_degree I g a₀
    simpa only [chosen,Int.cast_natCast,degree,pow_one] using norm t.val mark z hz
  · intro L _ _ _ _ _ j hj v onto
    rw [residue L j hj v onto,pol,Polynomial.map_prod]
    let y := closedAt L v
    apply filteredBlockRoots _ (fun t ↦ (((ρ t) (Fr y)).val.charpoly_monic.map e).ne_zero)
      β (i:ℤ) hq (residueDegree_pos (f) y.val y.property)
    exact fun t ↦ norm t y

end DimensionGrowth.Deligne
