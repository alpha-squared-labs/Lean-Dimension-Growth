/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedBlocks
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndSpectrum
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Realizing the full multiset of a single weight of a mixed curve
representation over a fixed finite coefficient extension. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped Classical

variable (B : BigEtaleSite.{0}) (U : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.obj U.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian U.obj] [Fact ℓ.Prime] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  [IsAffine U.obj]
  (j : CompactificationOf (Over.mk f)) (kbar : Type) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]
  [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
  (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)

local notation "Γ" x:arg => EtaleFundamentalGroup U.obj x
local notation "Fr" x:arg y:arg => geometricFrobeniusFamily f x y
local notation "radius" y:arg a:arg => ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f (y).val : ℤ) * (a) : ℝ) / 2)

include j kbar hcard in
/-- A finite extension of the coefficient field carries one continuous
representation for the entire chosen weight. Its closed-point Frobenius
polynomials retain every root of that weight with its original multiplicity. -/
theorem curveFrobenius_weightRepresentation (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) {r : ℕ}
    (ρ : Γ x →* GL (Fin r) ℚ_[ℓ]) (hr : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) (mixed : IsPointwiseMixedOfWeightLE f x (p^n) ι w ρ)
    (realizable : IsIotaRealizable f x ι ρ) (i : ℤ) :
    ∃ (E : IntermediateField ℚ_[ℓ] ℂ_[ℓ]) (d : ℕ) (b : Module.Basis (Fin d) ℚ_[ℓ] E)
      (ι' : E →+* ℂ) (s : ℕ) (σ : Γ x →* GL (Fin s) E),
      (∀ c, ι' (algebraMap ℚ_[ℓ] E c) = ι c) ∧ Continuous (restrictScalarsRep b σ) ∧
      ∀ y : closedPoints U.obj, ((σ (Fr x y)).val.charpoly.map ι').roots =
        ((ρ (Fr x y)).val.charpoly.map ι).roots.filter (fun z ↦ ‖z‖ = radius y i) := by
  classical
  obtain ⟨E,finiteE,P,δ,upper,pure⟩ := curveFrobenius_pureBlocks B U ℓ f j kbar p n hcard hℓp x ρ hr ι w mixed realizable
  let : FiniteDimensional ℚ_[ℓ] E := finiteE
  let : Algebra ℚ_[ℓ] ℂ := ι.toAlgebra
  let ι' := (IsAlgClosed.lift : E →ₐ[ℚ_[ℓ]] ℂ)
  have agrees (c : ℚ_[ℓ]) : ι' (algebraMap ℚ_[ℓ] E c) = ι c := ι'.commutes c
  choose β _ norms using fun t ↦ pure t ι'.toRingHom agrees
  let b := Module.finBasis ℚ_[ℓ] E
  let ρE := (Units.map (RingHom.mapMatrix (algebraMap ℚ_[ℓ] E)).toMonoidHom).comp ρ
  let Y := (MulAut.conj P⁻¹).toMonoidHom.comp ρE
  have eval (g : Γ x) : (Y g).val = P⁻¹.val * (ρ g).val.map (algebraMap ℚ_[ℓ] E) * P.val := by
    simp only [Y,ρE,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,Units.val_mul]
    rfl
  have hY : Continuous (restrictScalarsRep b Y) := by
    apply continuous_restrictScalarsRep
    simp_rw [eval,restrictScalarsMatrix_mul]
    exact (continuous_const.matrix_mul (continuous_restrictScalarsMatrix_map b (Units.continuous_val.comp hr))).matrix_mul continuous_const
  let : TopologicalSpace E := leftMulMatrixTopology b
  let J := Finset.univ.image δ
  obtain ⟨s,σ,hσ,factors⟩ := exists_selectedBlockRepresentation Y δ
    (fun g ↦ eval g ▸ upper g) (J.filter (fun t ↦ β t = i))
    ((continuous_iff_continuous_restrictScalarsRep b Y).mpr hY)
  refine ⟨E,_,b,ι'.toRingHom,s,σ,agrees,(continuous_iff_continuous_restrictScalarsRep b σ).mp hσ,?_⟩
  intro y
  let M := (Y (Fr x y)).val
  let L (t : ℤ) := (M.toSquareBlock δ t).charpoly.map ι'.toRingHom
  have nz (t : ℤ) : L t ≠ 0 := ((M.toSquareBlock δ t).charpoly_monic.map _).ne_zero
  have eq : M.charpoly = (ρ (Fr x y)).val.charpoly.map (algebraMap ℚ_[ℓ] E) := by
    dsimp only [M]
    rw [eval,← Matrix.charpoly_map,Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj' P _
  have tri : M.BlockTriangular δ := by
    change IsGradedUpper δ (Y _).val
    rw [eval]
    exact upper _
  have comp : ι'.toRingHom.comp (algebraMap ℚ_[ℓ] E) = ι := RingHom.ext agrees
  rw [factors,Polynomial.map_prod,← comp,← Polynomial.map_map,← eq,tri.charpoly_eq,Polynomial.map_prod]
  symm
  apply roots_filter_pureFactors J L nz (fun z ↦ ‖z‖ = radius y i) (fun t ↦ β t = i)
  intro t z hz
  have root := Polynomial.isRoot_of_mem_roots hz
  change ((((Y (Fr x y)).val.toSquareBlock δ t).charpoly.map ι'.toRingHom).IsRoot z) at root
  rw [eval] at root
  have h := norms t y z root
  have qpos : (1:ℝ) < ((p^n:ℕ):ℝ) := by rw [← hcard]; exact_mod_cast Fintype.one_lt_card (α := k)
  have dpos : (0:ℝ) < residueDegree f y.val := by exact_mod_cast residueDegree_pos f y.val y.property
  rw [h]
  constructor
  · intro eq
    have e := (Real.rpow_right_inj (by linarith : (0:ℝ) < ((p^n:ℕ):ℝ)) (by linarith : ((p^n:ℕ):ℝ) ≠ 1)).mp eq
    push_cast at e
    exact_mod_cast mul_left_cancel₀ dpos.ne' (by linarith : (residueDegree f y.val:ℝ) * β t = (residueDegree f y.val:ℝ) * i)
  · intro same
    rw [same]

end DimensionGrowth
