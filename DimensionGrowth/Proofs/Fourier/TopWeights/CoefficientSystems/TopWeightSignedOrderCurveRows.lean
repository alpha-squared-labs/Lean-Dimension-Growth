/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightLisseExactCompanions
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientUnitSpectrum
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAdicGenericOpen

/-! The actual Artin–Schreier–Kummer order lattice is a weight-zero
realizable input. Its compact rows in a smooth affine family of curves
therefore have arithmetic real companions on a common open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Matrix Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.SchemeMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
  [CommRing A] [Algebra L A] [Nontrivial A] [ConnectedSpace (Spec (.of A))]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P u : A) (unit : IsUnit u) (two : IsUnit (2:A))
  (x : GeometricPoint (Spec (.of A)))
local notation "K" => ↥(characterCoefficientField ι ψ)
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom
local notation "ρ" => signedPhaseRepresentation 2 P u unit two (χ) x
local notation "cont" => signedPhaseRepresentation_continuous 2 P u unit two (χ) x

/-- Every element of the rational monodromy of the signed character-order
lattice has finite order. This uses both factors of the prescribed character. -/
theorem signedPhaseRepresentation_finiteOrder (g : EtaleFundamentalGroup (Spec (.of A)) x) :
    IsOfFinOrder ((ρ) g) := by
  apply (Units.map (Algebra.leftMulMatrix (Module.finBasis ℚ_[2] (K))).toMonoidHom).isOfFinOrder
  apply IsOfFinOrder.mul
  · exact (χ).toMonoidHom.toHomUnits.isOfFinOrder (isOfFinOrder_of_finite (_ : Multiplicative L))
  · exact (Units.map (Int.castRingHom (K)).toMonoidHom).isOfFinOrder (isOfFinOrder_of_finite (_ : ℤˣ))

private theorem unitRoots_of_finiteOrder {r : ℕ} (M : GL (Fin r) ℚ_[2]) (fin : IsOfFinOrder M)
    (e : ℚ_[2] →+* ℂ) {z : ℂ} (hz : (M.val.charpoly.map e).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨m,hm,power⟩ := fin.exists_pow_eq_one
  rw [←Matrix.charpoly_mulVecLin] at hz
  have root := isRoot_charpoly_map_pow e hz m
  rw [←Matrix.mulVecLin_pow, Matrix.charpoly_mulVecLin,←Units.val_pow_eq_pow_val, power,
    Units.val_one, Matrix.charpoly_one] at root
  apply Complex.norm_eq_one_of_pow_eq_one _ hm.ne'
  simpa [Polynomial.IsRoot,sub_eq_zero] using (show z ^ m - 1 = 0 ∧ r ≠ 0 from by simpa [Polynomial.IsRoot] using root).1

variable [IsNoetherianRing A] (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
local notation "U" => B.obj (Spec (.of A)) hA
local notation "G" => signedOrderAdicSheaf (L:=L) ι ψ P u unit two x B hA
local instance : IsNoetherian (B.obj _ hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

/-- At every rational coefficient embedding the original integral order
sheaf has weight zero at every closed point and one global real companion. -/
theorem signedOrderAdic_weightZeroRealizable
    {F : Type} [Field F] [Finite F] (f : (U).obj ⟶ Spec (.of F)) [LocallyOfFiniteType f]
    (q : ℕ) (e : ℚ_[2] →+* ℂ) :
    LAdicSheaf.IsPointwiseMixedOfWeightLE B (U) 2 f (G) q e 0 ∧
    LAdicSheaf.IsIotaRealizable B (U) 2 f (G) e := by
  obtain ⟨α,β,n,ab,ba⟩ := signedOrderAdicSheaf_isogeny (L:=L) ι ψ P u unit two x B hA
  have eqn (y : closedPoints (U).obj) :
      (LAdicSheaf.rationalStalkFrobenius B (U) 2 (G) y.val (finite_residueField f y.val y.property)).charpoly =
        ((ρ) (geometricFrobeniusFamily f x y)).val.charpoly := by
    have := finite_residueField f y.val y.property
    exact (LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny B (U) 2 α β n ab ba (frobeniusPointHom (U).obj y.val)).trans
      (charpoly_rationalStalkFrobenius_representationSheaf_eq B (U) x f (ρ) (cont) y)
  have roots (y : closedPoints (U).obj) := @unitRoots_of_finiteOrder _ ((ρ) (geometricFrobeniusFamily f x y))
    (signedPhaseRepresentation_finiteOrder ι ψ P u unit two x _) e
  constructor
  · intro y z hz
    rw [eqn] at hz
    exact ⟨0,le_rfl,by simpa using roots y hz⟩
  · obtain ⟨s,τ,ct,real⟩ := unitSpectrum_realizable f x (ρ) (cont) e (fun y _ hz ↦ roots y hz)
    apply (LAdicSheaf.isIotaRealizable_iff_charpoly B (U) 2 f (G) e).mpr
    refine ⟨LAdicSheaf.representationSheaf B (U) x τ ct,LAdicSheaf.representationSheaf_isLisse B (U) x τ ct,fun y j ↦ ?_⟩
    rw [eqn,charpoly_rationalStalkFrobenius_representationSheaf_eq B (U) x f τ ct y]
    exact real y j

/-- For any separated finite-type family with this signed lisse coefficient,
the ordinary compact row has the pointwise weight bound in its degree. -/
theorem signedOrderAdic_compactRowWeights {F : Type} [Field F] [Fintype F]
    (p n : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^n) (away : 2 ≠ p) (e : ℚ_[2] →+* ℂ)
    (W : B.Scheme) [IsNoetherian W.obj] (g : (U) ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)]
    [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : W.obj ⟶ Spec (.of F)) [LocallyOfFiniteType f]
    (i : ℕ) : LAdicSheaf.IsPointwiseMixedOfWeightLE B W 2 f
      (LAdicSheaf.higherDirectImageShriekFamily B 2 g J (G) i) (p^n) e i := by
  have h := signedOrderAdic_weightZeroRealizable (L:=L) ι ψ P u unit two x B hA (B.inclusion.map g ≫ f) (p^n) e
  simpa using compactDirectImage_pointwiseWeights B p n card away e (U) W g J f (G) 0
    (Fourier.signedOrderAdic_isLisse (L:=L) ι ψ P u unit two x B hA) h.1 h.2 i

/-- On a common open of the base of a smooth affine curve family, each
actual compact row of the signed order lattice is lisse, realizable and has
weight at most its degree. Every lisse quotient of a row is realizable on
each connected subopen as well. -/
theorem signedOrderAdic_curveRowCompanions {F : Type} [Field F] [Fintype F]
    (p n : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^n) (away : 2 ≠ p) (e : ℚ_[2] →+* ℂ)
    (W : B.Scheme) [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
    (g : (U) ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] [SmoothOfRelativeDimension 1 (B.inclusion.map g)] [IsAffineHom (B.inclusion.map g)]
    (f : W.obj ⟶ Spec (.of F)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    ∃ O : W.obj.Opens, (O : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj] (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)],
        Set.range (B.inclusion.map j).base ⊆ (O : Set W.obj) → ∀ (a : Y ⟶ (U)) (g' : Y ⟶ V)
        [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
        (J : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j) → ∀ i : ℕ,
        let T := LAdicSheaf.higherDirectImageShriekFamily B 2 g' J (LAdicSheaf.inverseImage a (G)) i
        let fV := B.inclusion.map j ≫ f
        T.IsLisse ∧ LAdicSheaf.IsIotaRealizable B V 2 fV T e ∧
          LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 fV T (p^n) e i ∧
          ∀ [ConnectedSpace V.obj] (C : LAdicSheaf.{0,1} B V 2), C.IsLisse → ∀ α : T ⟶ C,
            (∀ y : closedPoints V.obj, Function.Surjective (LAdicSheaf.rationalStalkMap α (geometricPointAt V.obj y.val))) →
            LAdicSheaf.IsIotaRealizable B V 2 fV C e := by
  have h := signedOrderAdic_weightZeroRealizable (L:=L) ι ψ P u unit two x B hA (B.inclusion.map g ≫ f) (p^n) e
  obtain ⟨O,nonempty,rows⟩ := smoothCurveFamily_genericWeightLocus B p n card away e (U) W g f (G) 0
    (Fourier.signedOrderAdic_isLisse (L:=L) ι ψ P u unit two x B hA) h.1 h.2
  refine ⟨O,nonempty,?_⟩
  intro V Y _ _ j _ inside a g' _ _ _ J square i
  obtain ⟨ls,real,wt⟩ := rows V Y j inside a g' J square i
  refine ⟨ls,real,by simpa using wt,?_⟩
  intro conn C hl α sur
  exact lisseRealizable_of_surjective B V (B.inclusion.map j ≫ f) e ls hl α sur real

end DimensionGrowth
