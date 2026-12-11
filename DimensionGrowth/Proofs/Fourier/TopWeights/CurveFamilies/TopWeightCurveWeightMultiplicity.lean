/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveFrobeniusBlocks
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Multiplicities of weights in the Frobenius characteristic polynomial
of one mixed realizable lisse system on a smooth affine curve. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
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

include j kbar hcard in
/-- On a smooth geometrically connected affine curve the multiplicity of
any fixed weight in the actual closed-point spectra is constant. -/
theorem curveFrobenius_weightMultiplicity (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) {r : ℕ}
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) (hmix : IsPointwiseMixedOfWeightLE f x (p ^ n) ι w ρ)
    (hreal : IsIotaRealizable f x ι ρ) (i : ℤ) : ∃ rank : ℕ, ∀ y : closedPoints U.obj,
      ((((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).roots.filter
        (fun z ↦ ‖z‖ = ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f y.val : ℤ) * i : ℝ) / 2)))).card = rank := by
  classical
  obtain ⟨E,finiteE,P,δ,upper,pure⟩ := curveFrobenius_pureBlocks B U ℓ f j kbar p n hcard hℓp x ρ hρ ι w hmix hreal
  let : Algebra ℚ_[ℓ] ℂ := ι.toAlgebra
  let ι' := (IsAlgClosed.lift : E →ₐ[ℚ_[ℓ]] ℂ)
  have agrees (c : ℚ_[ℓ]) : ι' (algebraMap ℚ_[ℓ] E c) = ι c := ι'.commutes c
  choose β _ absval using fun t ↦ pure t ι'.toRingHom agrees
  let J := Finset.univ.image δ
  let D (t : ℤ) := Fintype.card {l // δ l = t}
  refine ⟨∑ t ∈ J, if β t = i then D t else 0,?_⟩
  intro y
  let Y := P⁻¹.val * (ρ (geometricFrobeniusFamily f x y)).val.map (algebraMap ℚ_[ℓ] E) * P.val
  let L (t : ℤ) := (Y.toSquareBlock δ t).charpoly.map ι'.toRingHom
  have factors : (ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι = ∏ t ∈ J, L t := by
    have eq : Y.charpoly = (ρ (geometricFrobeniusFamily f x y)).val.charpoly.map (algebraMap ℚ_[ℓ] E) := by
      dsimp only [Y]
      rw [← Matrix.charpoly_map,Matrix.coe_units_inv]
      exact Matrix.charpoly_units_conj' P _
    have tri : Y.BlockTriangular δ := fun l m h ↦ upper _ l m h
    have comp : ι'.toRingHom.comp (algebraMap ℚ_[ℓ] E) = ι := RingHom.ext agrees
    rw [← comp,←Polynomial.map_map,← eq,tri.charpoly_eq,Polynomial.map_prod]
  let q : ℝ := (p ^ n : ℕ)
  have hq : 1 < q := by dsimp [q]; rw [← hcard]; exact_mod_cast Fintype.one_lt_card (α := k)
  let weight (a : ℤ) := q ^ (((residueDegree f y.val : ℤ) * a : ℝ) / 2)
  have unique {a b : ℤ} (same : weight a = weight b) : a = b := by
    have deg : (0:ℝ) < residueDegree f y.val := by exact_mod_cast residueDegree_pos f y.val y.property
    have same := (Real.rpow_right_inj (by linarith : 0 < q) (by linarith : q ≠ 1)).mp same
    push_cast at same
    exact_mod_cast (mul_left_cancel₀ deg.ne' (by linarith : (residueDegree f y.val : ℝ) * a = (residueDegree f y.val : ℝ) * b))
  let sel := fun z : ℂ ↦ ‖z‖ = weight i
  have atBlock (t : ℤ) : ((L t).roots.filter sel).card = if β t = i then D t else 0 := by
    have pureBlock (z : ℂ) (hz : z ∈ (L t).roots) : ‖z‖ = weight (β t) :=
      absval t y z (Polynomial.isRoot_of_mem_roots hz)
    by_cases same : β t = i
    · rw [ite_eq_left same,Multiset.filter_eq_self.mpr (fun z hz ↦ (pureBlock z hz).trans (congrArg weight same)),
        IsAlgClosed.card_roots_eq_natDegree,Polynomial.natDegree_map_eq_of_injective ι'.injective,Matrix.charpoly_natDegree_eq_dim]
    · rw [ite_eq_right same,Multiset.filter_eq_nil.mpr (fun z hz h ↦ same (unique ((pureBlock z hz).symm.trans h)))]
      rfl
  change (((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).roots.filter sel).card = _
  rw [factors,Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ((Y.toSquareBlock δ t).charpoly_monic.map _).ne_zero),
    Multiset.filter_bind,Multiset.card_bind]
  change ∑ t ∈ J, ((L t).roots.filter sel).card = _
  exact Finset.sum_congr rfl (fun t _ ↦ atBlock t)

end DimensionGrowth
