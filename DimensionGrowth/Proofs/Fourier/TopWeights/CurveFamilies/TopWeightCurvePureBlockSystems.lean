/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveWeightRepresentation

/-! A single family of positive-rank continuous coefficient representations
realizes the pure blocks simultaneously at every extension of the embedding. -/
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
/-- A mixed realizable lisse representation on the curve splits at the
level of Frobenius polynomials into positive-rank continuous pure blocks.
The same representations work at every coefficient embedding. -/
theorem curveFrobenius_pureBlockSystems (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) {r : ℕ}
    (ρ : Γ x →* GL (Fin r) ℚ_[ℓ]) (hr : Continuous ρ) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)
    (mixed : IsPointwiseMixedOfWeightLE f x (p^n) ι w ρ) (realizable : IsIotaRealizable f x ι ρ) :
    ∃ (E : IntermediateField ℚ_[ℓ] ℂ_[ℓ]) (d : ℕ) (b : Module.Basis (Fin d) ℚ_[ℓ] E)
      (J : Finset ℤ) (r' : J → ℕ) (σ : (t : J) → Γ x →* GL (Fin (r' t)) E),
      (∀ t, 0 < r' t ∧ Continuous (restrictScalarsRep b (σ t))) ∧
      (∀ g, (ρ g).val.charpoly.map (algebraMap ℚ_[ℓ] E) = ∏ t, (σ t g).val.charpoly) ∧
      ∀ (t : J) (e : E →+* ℂ), (∀ c, e (algebraMap ℚ_[ℓ] E c) = ι c) →
        ∃ u : ℤ, u ≤ w ∧ ∀ y z, ((σ t (Fr x y)).val.charpoly.map e).IsRoot z →
          ‖z‖ = (((p^n:ℕ):ℝ)^((u:ℝ)/2)) ^ residueDegree f y.val := by
  classical
  obtain ⟨E,finiteE,P,δ,upper,pure⟩ := curveFrobenius_pureBlocks B U ℓ f j kbar p n hcard hℓp x ρ hr ι w mixed realizable
  let : FiniteDimensional ℚ_[ℓ] E := finiteE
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
  have one (t : J) : ∃ (s : ℕ) (τ : Γ x →* GL (Fin s) E), Continuous τ ∧
      ∀ g, (τ g).val.charpoly = ((Y g).val.toSquareBlock δ t.val).charpoly := by
    obtain ⟨s,τ,ct,eq⟩ := exists_selectedBlockRepresentation Y δ (fun g ↦ eval g ▸ upper g)
      {t.val} ((continuous_iff_continuous_restrictScalarsRep b Y).mpr hY)
    exact ⟨s,τ,ct,fun g ↦ by simpa only [Finset.prod_singleton] using eq g⟩
  choose rank σ ct pol using one
  refine ⟨E,_,b,J,rank,σ,?_,?_,?_⟩
  · intro t
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp t.property
    have : Nonempty {a // δ a = t.val} := ⟨i,hi⟩
    have dim := congrArg Polynomial.natDegree (pol t 1)
    simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at dim
    exact ⟨dim ▸ Fintype.card_pos,(continuous_iff_continuous_restrictScalarsRep b _).mp (ct t)⟩
  · intro g
    have tri : (Y g).val.BlockTriangular δ := fun i j h ↦ eval g ▸ upper g i j h
    have eq : (Y g).val.charpoly = (ρ g).val.charpoly.map (algebraMap ℚ_[ℓ] E) := by
      rw [eval,← Matrix.charpoly_map,Matrix.coe_units_inv]
      exact Matrix.charpoly_units_conj' P _
    rw [← eq,tri.charpoly_eq]
    simp only [pol]
    exact (Finset.prod_coe_sort J _).symm
  · intro t e he
    obtain ⟨u,hu,abs⟩ := pure t.val e he
    refine ⟨u,hu,fun y z hz ↦ ?_⟩
    rw [pol,eval] at hz
    rw [abs y z hz,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring

end DimensionGrowth
