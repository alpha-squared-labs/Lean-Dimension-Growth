/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMixedPrincipalMonodromy
import all DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBlockPointTraces

/-! The original weight filter of a representation over the finite
coefficient field of a character. A real companion at each conjugate
embedding gives pure radii on the detected curves. The filtration then
uses the radius at the marked point and requires no integral weight labels. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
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
local notation "mark" => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=K) a₀
local notation "Fr" y:arg => geometricFrobeniusFamily (f) x (y)

variable {E : Type} [Field E] [Algebra ℚ_[2] E] {l r : ℕ} (bE : Module.Basis (Fin l) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →* GL (Fin r) E) (cont : Continuous (restrictScalarsRep bE ρ))
    (e : E →+* ℂ)

include odd desc size nt cont a₀ in
/-- Select the blocks of the prescribed radius at the mark. The radius
may vary with the coefficient embedding, and the selected family may be empty. -/
theorem arithmeticSeed_coefficientPrincipalPiece_of_blockRadii
    (allRadii : ∀ (L : Type) [Field L] [Algebra ℚ_[2] L] [Algebra E L] [IsScalarTower ℚ_[2] E L]
      [Algebra L ℂ_[2]] [IsScalarTower ℚ_[2] L ℂ_[2]] {s : ℕ} (b' : Module.Basis (Fin s) ℚ_[2] L)
      {J : Type} [Fintype J] (rank : J → ℕ) (ξ : (t : J) → EtaleFundamentalGroup (X) x →* GL (Fin (rank t)) L),
      (∀ t, 0 < rank t ∧ Continuous (restrictScalarsRep b' (ξ t)) ∧ IsIrreducibleAfterScalarExtension ℂ_[2] (ξ t)) →
      (∀ γ, (ρ γ).val.charpoly.map (algebraMap E L) = ∏ t, (ξ t γ).val.charpoly) →
      ∀ h : L →+* ℂ, (∀ c, h (algebraMap ℚ_[2] L c) = e (algebraMap ℚ_[2] E c)) →
      ∀ t, ∃ β : ℝ, 0 < β ∧ ∀ y z, ((ξ t (Fr y)).val.charpoly.map h).IsRoot z →
        ‖z‖ = β^residueDegree (f) y.val)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        let y := closedAt L a
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          ((ρ (Fr y)).val.charpoly.map e).roots.filter (fun z ↦
            ‖z‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val)) :
    TopWeightPiece (H) A ψ i d (S) := by
  classical
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis bE
  let jD : E →ₐ[ℚ_[2]] ℂ_[2] := IsAlgClosed.lift
  let : Algebra E ℂ_[2] := jD.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[2] E ℂ_[2] := IsScalarTower.of_algebraMap_eq (fun t ↦ (jD.commutes t).symm)
  let B := BigEtaleSite.containing (X)
  let U := B.obj (X) (BigEtaleSite.contains_containing _)
  obtain ⟨L,l',b',J,rank,ξ,blocks,pol⟩ := coefficientRepresentation_irreducibleBlocks B U x bE ℂ_[2] ρ cont
  have : FiniteDimensional ℚ_[2] L := Module.Finite.of_basis b'
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ_[2] E L
  have : IsScalarTower ℚ_[2] L ℂ_[2] := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let : Algebra E ℂ := e.toAlgebra
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have : Module.IsTorsionFree E L := ⟨fun {u} hu v w h ↦
    mul_left_cancel₀ ((map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr (isRegular_iff_ne_zero.mp hu)) (by
      simpa only [Algebra.smul_def] using h)⟩
  let h₀ : L →ₐ[E] ℂ := IsAlgClosed.lift
  have comp : h₀.toRingHom.comp (algebraMap E L) = e := RingHom.ext h₀.commutes
  have pure (h : L →+* ℂ) (agree : ∀ a, h (algebraMap ℚ_[2] L a) = h₀ (algebraMap ℚ_[2] L a)) :=
    allRadii L b' rank ξ blocks pol h (fun a ↦ (agree a).trans
      ((congrArg h₀ (IsScalarTower.algebraMap_apply ℚ_[2] E L a)).trans (h₀.commutes _)))
  choose β positive radii using pure h₀.toRingHom (fun _ ↦ rfl)
  let target := (Fintype.card K : ℝ)^((i:ℝ)/2)
  have targetPos : 0 < target := Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos) _
  let keep := Finset.univ.filter fun t : J ↦ β t = target
  apply arithmeticSeed_markedBlockPrincipalPiece raw ι I g A ψ odd desc size nt i d x a₀ L b'
    (fun t : keep ↦ rank t.val) (fun t ↦ ξ t.val) (fun t ↦ (blocks t.val).2.1) (fun t ↦ (blocks t.val).1) h₀.toRingHom
  · exact fun t h hh ↦ pure h hh t.val
  · refine ⟨target,targetPos,fun t z hz ↦ ?_⟩
    rw [radii t.val mark z hz,principalParameter_rationalPoint_degree I g a₀,pow_one]
    exact (Finset.mem_filter.mp t.property).2
  · intro F _ _ _ _ _ j hj a onto
    rw [residue F j hj a onto]
    let y := closedAt F a
    let P (t : J) := (ξ t (Fr y)).val.charpoly.map h₀.toRingHom
    have hs := congrArg (Polynomial.map h₀.toRingHom) (pol (Fr y))
    rw [Polynomial.map_map,comp,Polynomial.map_prod] at hs
    rw [hs]
    have nz (t : J) : P t ≠ 0 := ((ξ t (Fr y)).val.charpoly_monic.map _).ne_zero
    change (∏ t, P t).roots.filter (fun z ↦ ‖z‖ = target^residueDegree (f) y.val) =
      ∑ t : keep, (P t.val).roots
    have same (t : J) (z : ℂ) (hz : z ∈ (P t).roots) :
        ‖z‖ = target^residueDegree (f) y.val ↔ β t = target := by
      rw [radii t y z (Polynomial.isRoot_of_mem_roots hz)]
      exact pow_left_inj₀ (positive t).le targetPos.le (residueDegree_pos (f) y.val y.property).ne'
    rw [roots_filter_pureFactors Finset.univ P nz _ _ same,rootsProduct _ P nz]
    exact (Finset.sum_coe_sort keep _).symm

include odd desc size nt cont in
/-- In a single finite coefficient field, the real companions of the different
coefficient embeddings suffice to select entire factors at the original
embedding, including when the selected multiset is empty. Only the
Frobenius polynomials over the residue fields have to be compared. -/
theorem arithmeticSeed_coefficientPrincipalPiece_of_testCurves
    (curves : ∀ Y : FiniteEtaleOver (X), ConnectedSpace Y.left → HasConnectedMonodromyTestCurves (f) mark Y)
    (real : ∀ h : E →+* ℂ, (∀ a, h (algebraMap ℚ_[2] E a) = e (algebraMap ℚ_[2] E a)) →
      ∃ (m : ℕ) (τ : EtaleFundamentalGroup (X) x →* GL (Fin m) E),
        Continuous (restrictScalarsRep bE τ) ∧ ∀ y : closedPoints (X), ∀ a : ℕ,
          h (((ρ (Fr y)).val.charpoly * (τ (Fr y)).val.charpoly).coeff a) ∈ Set.range ((↑) : ℝ → ℂ))
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        let y := closedAt L a
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          ((ρ (Fr y)).val.charpoly.map e).roots.filter (fun z ↦
            ‖z‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val)) :
    TopWeightPiece (H) A ψ i d (S) := by
  classical
  apply arithmeticSeed_coefficientPrincipalPiece_of_blockRadii raw ι I g A ψ odd desc size nt i d x a₀ bE ρ cont e _ residue
  intro L _ _ _ _ _ _ s b' J _ rank ξ blocks pol h agree
  let B := BigEtaleSite.containing (X)
  let U := B.obj (X) (BigEtaleSite.contains_containing _)
  have hp : 2 ≠ ringChar K := fun h ↦ odd ((Algebra.ringChar_eq k K).trans h.symm)
  let hE := h.comp (algebraMap E L)
  have onQ (a : ℚ_[2]) : hE (algebraMap ℚ_[2] E a) = e (algebraMap ℚ_[2] E a) :=
    (congrArg h (IsScalarTower.algebraMap_apply ℚ_[2] E L a).symm).trans (agree a)
  obtain ⟨m,τ,cτ,ht⟩ := real hE onQ
  let τ' := (GeneralLinearGroup.map (algebraMap E L)).comp τ
  have cτ' : Continuous (restrictScalarsRep b' τ') := continuous_restrictScalarsRep_map B U x bE b' cτ
  apply irreducibleCoefficientBlocks_globalRadii (f) x hp b' rank ξ (fun t ↦ (blocks t).2.1)
    (fun t ↦ (blocks t).1) (fun t ↦ (blocks t).2.2) τ' cτ' h _ mark
    (principalParameter_rationalPoint_degree I g a₀) curves
  intro y a
  rw [←pol,show (τ' (Fr y)).val.charpoly = (τ (Fr y)).val.charpoly.map (algebraMap E L) from Matrix.charpoly_map _ _,
    ←Polynomial.map_mul,Polynomial.coeff_map]
  exact ht y a

end DimensionGrowth.Deligne
