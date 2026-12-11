/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightConstantFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightScalarCharacterTwist
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The determinant at a closed mark defines a continuous geometrically
constant character over the coefficient field of the block. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-- A common radius of the embedded roots determines the absolute value
of the determinant, including all multiplicities. -/
theorem determinant_norm_of_pureRoots {E : Type*} [Field E] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) E) (θ : E →+* ℂ) {R : ℝ}
    (pure : ∀ z : ℂ, (M.charpoly.map θ).IsRoot z → ‖z‖ = R) : ‖θ M.det‖ = R^r := by
  let A := M.map θ
  have eq : A.charpoly = M.charpoly.map θ := Matrix.charpoly_map _ _
  let Z := A.charpoly.roots
  have maps : Z.map norm = Z.map (fun _ ↦ R) :=
    Multiset.map_congr rfl (fun z hz ↦ pure z (eq ▸ (Polynomial.isRoot_of_mem_roots hz)))
  have card : Z.card = r := (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm.trans
    (A.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _))
  rw [RingHom.map_det,RingHom.mapMatrix_apply,show (M.map θ).det = Z.prod from A.det_eq_prod_roots_charpoly,
    Multiset.norm_prod,maps,Multiset.map_const',Multiset.prod_replicate,card]

/-- Compose a constant arithmetic character in the profinite fundamental
group with the determinant of the actual continuous representation. -/
theorem exists_determinantFrobeniusCharacter {k : Type} [Field k] [Fintype k]
    {X : Scheme.{0}} [ConnectedSpace X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : GeometricPoint X) {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
    {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E) (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep b ρ)) (a : closedPoints X) :
    ∃ χ : EtaleFundamentalGroup X x →* Eˣ, (letI := leftMulMatrixTopology b; Continuous χ) ∧
      (∀ g ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, χ g = 1) ∧
      ∀ y : closedPoints X, χ (geometricFrobeniusFamily f x y) =
        (GeneralLinearGroup.det (ρ (geometricFrobeniusFamily f x a))) ^ residueDegree f y.val := by
  let p := ringChar k
  have : CharP k p := ringChar.charP k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨n,_,card⟩ := FiniteField.card k p
  have := compactSpace_etaleFundamentalGroup X x
  have := t2Space_etaleFundamentalGroup X x
  obtain ⟨c,hc,geom,atFrob⟩ := constantFrobenius_hom f x p n card (geometricFrobeniusFamily f x a)
  let χ := GeneralLinearGroup.det.comp (ρ.comp c)
  let := leftMulMatrixTopology b
  have := isTopologicalRing_leftMulMatrixTopology b
  have lc : Continuous ρ := (continuous_iff_continuous_restrictScalarsRep b ρ).mpr ct
  have det : Continuous (fun g ↦ ((χ g : Eˣ) : E)) := (Units.continuous_val.comp (lc.comp hc)).matrix_det
  refine ⟨χ,Units.continuous_iff.mpr ⟨det,?_⟩,fun g hg ↦ ?_,fun y ↦ ?_⟩
  · simpa only [map_inv,Function.comp_def] using det.comp continuous_inv
  · simp only [χ,MonoidHom.comp_apply,geom g hg,map_one]
  · simp only [χ,MonoidHom.comp_apply,atFrob,map_pow]

/-- Removing an inverse scalar twist recovers the absolute values of the
original roots from the unit roots of the twist, at the same embedding. -/
theorem inverseCharacterTwist_radius_of_unitRoots {G E : Type*} [Group G] [Field E]
    (χ : G →* Eˣ) {r : ℕ} (ρ : G →* GL (Fin r) E) (θ : E →+* ℂ) (g : G)
    (unit : ∀ z, (((inverseCharacterTwist χ ρ g).val.charpoly).map θ).IsRoot z → ‖z‖ = 1)
    {z : ℂ} (hz : ((ρ g).val.charpoly.map θ).IsRoot z) : ‖z‖ = ‖θ (χ g)‖ := by
  let A := (inverseCharacterTwist χ ρ g).val
  let c : E := χ g
  have back : c • A = (ρ g).val := by
    rw [show A = ((χ g : E)⁻¹) • (ρ g).val from inverseCharacterTwist_val χ ρ g,
      smul_smul,show c * (χ g : E)⁻¹ = 1 from mul_inv_cancel₀ (χ g).ne_zero,one_smul]
  have lin : (c • A).mulVecLin = c • A.mulVecLin := by
    apply LinearMap.ext
    exact fun v ↦ Matrix.smul_mulVec c A v
  rw [←back,← Matrix.charpoly_mulVecLin,lin] at hz
  have root := isRoot_charpoly_div_of_isRoot_charpoly_smul θ A.mulVecLin (χ g).ne_zero hz
  rw [Matrix.charpoly_mulVecLin] at root
  have radius := unit _ root
  rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr ((map_ne_zero θ).mpr (χ g).ne_zero))] at radius
  exact radius

end DimensionGrowth
