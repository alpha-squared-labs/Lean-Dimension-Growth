/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilGlobalTwistedSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGroupRingDual

/-! Ordinary global functionals on the finite étale sheaves. A compatible
family of global sheaf maps to the constant coefficient lines has a unique
integral pairing on the geometric germs. Its specialization at a nontrivial
original-field character vanishes. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial Opposite
open scoped Classical TensorProduct
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)]
  (m d e : K) (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
    eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
  {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
local notation "F₀" => RatFunc K
local notation "Ω₀" => GenericPoint K
local notation "𝒮" => Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e))
local notation "q" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap F₀ Ω₀) f))
local notation "Φ" => Scheme.pointSmallEtale q
local notation "b" => evaluationCompatibleBases (Ω := Ω₀) m d e RatFunc.X f over
local notation "M" => coherentDualGerms m d e RatFunc.X f over root b
local notation "D" n => torsionTwistedDual m d e n k
local notation "N" n => ModuleCat.of (Level k n) (Level k n)
local notation "Λ" => Integral k

abbrev levelGlobalDualForm (n : ℕ) :=
  (D n) ⟶ (constantSheaf (Scheme.smallEtaleTopology 𝒮) (ModuleCat (Level k n))).obj (N n)

local notation "L" n => levelGlobalDualForm (k := k) m d e n

/-- Evaluate a global finite-level functional on a component of the
integral coherent-germ module. -/
def evaluateGlobalDualForm (n : ℕ) (a : L n) :
    M →ₗ[Λ] (ModuleCat.restrictScalars (modPow k n)).obj (N n) :=
  ((ModuleCat.restrictScalars (modPow k n)).map
    ((Φ).sheafFiber.map a ≫ (constantModuleGerm q (N n)).hom)).hom.comp
      ((LinearMap.proj n).comp (M).subtype)

local notation "ev" => evaluateGlobalDualForm m d e f over root
local notation "τ" => coherentDualGermAction m d e RatFunc.X f over root b

/-- Global finite forms are Galois-invariant on the actual geometric germs. -/
theorem evaluateGlobalDualForm_fixed (n : ℕ) (a : L n) (g : GeometricGroup K) (v : M) :
    ev n a (τ g v) = ev n a v := by
  let c := (constantModuleGerm q (N n)).hom
  change c ((Φ).sheafFiber.map a ((τ g v).val n)) = c ((Φ).sheafFiber.map a (v.val n))
  exact (congrArg (fun w ↦ c ((Φ).sheafFiber.map a w))
    (coherentDualGermAction_level m d e RatFunc.X f over root b g v n)).trans
      (globalFunctionalGerm_fixed (D n) q a (AffineEtaleStalk.pointMap f g) _)

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "sp" => specialize k ι ψ
local notation "σ" => specializedDualGermRepresentation m d e RatFunc.X f over root b ι ψ

private theorem compatibleGermForms_lift
    (l : ∀ n, M →ₗ[Λ] (ModuleCat.restrictScalars (modPow k n)).obj (N n))
    (compatible : ∀ i j (ij : i ≤ j) (v : M), reduce k ij (l j v) = l i v) :
    ∃! ℓ : M →ₗ[Λ] Λ, ∀ n v, modPow k n (ℓ v) = l n v := by
  let lift (v : M) := existsUnique_integral k (fun n ↦ l n v) (fun i j ij ↦ compatible i j ij v)
  let ℓ : M →ₗ[Λ] Λ := {
    toFun := fun v ↦ (lift v).choose
    map_add' := fun v w ↦ modPow_ext k fun n ↦ ((lift (v+w)).choose_spec.1 n).trans
      (((l n).map_add v w).trans ((congrArg₂ (fun s t : Level k n ↦ s+t)
        ((lift v).choose_spec.1 n).symm ((lift w).choose_spec.1 n).symm).trans
          ((modPow k n).map_add _ _).symm))
    map_smul' := fun r v ↦ modPow_ext k fun n ↦ by
      rw [(lift (r • v)).choose_spec.1]
      change l n (r • v) = modPow k n (r * (lift v).choose)
      rw [map_mul,(lift v).choose_spec.1]
      exact (l n).map_smul r v }
  have value (n : ℕ) (v : M) : modPow k n (ℓ v) = l n v := (lift v).choose_spec.1 n
  exact ⟨ℓ,value,fun ℓ' hℓ' ↦ LinearMap.ext fun x ↦
    modPow_ext k fun n ↦ (hℓ' n x).trans (value n x).symm⟩

private theorem compatibleGermForms_specialize_zero (large : 3 < p) (nt : ψ ≠ 1)
    (l : ∀ n, M →ₗ[Λ] (ModuleCat.restrictScalars (modPow k n)).obj (N n))
    (invariant : ∀ n g v, l n (τ g v) = l n v)
    (compatible : ∀ i j (ij : i ≤ j) (v : M), reduce k ij (l j v) = l i v) :
    ∃! ℓ : M →ₗ[Λ] Λ, (∀ n v, modPow k n (ℓ v) = l n v) ∧
      ∀ v, sp (ℓ v) = 0 := by
  obtain ⟨ℓ,value,unique⟩ := compatibleGermForms_lift m d e f over root l compatible
  have fixed (g : GeometricGroup K) (v : M) : ℓ (τ g v) = ℓ v :=
    modPow_ext k fun n ↦ (value n _).trans ((invariant n g v).trans (value n v).symm)
  refine ⟨ℓ,⟨value,?_⟩, fun ℓ' hℓ' ↦ unique ℓ' hℓ'.1⟩
  let := (sp).toAlgebra
  let scalarForm := (Algebra.linearMap Λ Coeff).comp ℓ
  let linearForm := scalarForm.liftBaseChange Coeff
  have inv (g : GeometricGroup K) : linearForm.comp (σ g) = linearForm := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul c v =>
      change c • sp (ℓ (τ g v)) = c • sp (ℓ v)
      rw [fixed]
  let hc := genericSpecializedDualGerm_coinvariants m d e f over root ι ψ large nt
  let dsc := Representation.Coinvariants.lift σ linearForm inv
  intro v
  let x := (1 : Coeff) ⊗ₜ[Λ] v
  have hz := congrArg dsc (hc.elim (Representation.Coinvariants.mk σ x) 0)
  exact (LinearMap.liftBaseChange_one_tmul Coeff scalarForm v).symm.trans (hz.trans dsc.map_zero)

/-- Compatible global finite-level maps to the constant sheaves lift
uniquely to an integral linear form, whose characteristic-zero
specialization is zero on the entire module for a nontrivial character. -/
theorem coherentGlobalDualForms_specialize_zero (large : 3 < p) (nt : ψ ≠ 1)
    (a : ∀ n, L n) (compatible : ∀ i j (ij : i ≤ j) (v : M),
      reduce k ij (ev j (a j) v) = ev i (a i) v) :
    ∃! ℓ : M →ₗ[Λ] Λ, (∀ n v, modPow k n (ℓ v) = ev n (a n) v) ∧
      ∀ v, sp (ℓ v) = 0 :=
  compatibleGermForms_specialize_zero m d e f over root ι ψ large nt (fun n ↦ ev n (a n))
    (fun n ↦ evaluateGlobalDualForm_fixed m d e f over root n (a n)) compatible

local notation "R" n => ZMod (2^n)
set_option quotPrecheck false in
local notation "res" n => ModuleCat.restrictScalars.{0} (algebraMap (R n) (Level k n))

/-- An ordinary dual section has values in ℤ/2ⁿ and is linear over ℤ/2ⁿ
after restriction of the group-ring coefficients. -/
abbrev levelOrdinaryDualForm (n : ℕ) :=
  (sheafCompose (Scheme.smallEtaleTopology 𝒮) (res n)).obj (D n) ⟶
    (constantSheaf (Scheme.smallEtaleTopology 𝒮) (ModuleCat.{0} (R n))).obj (ModuleCat.of (R n) (R n))

def evaluateOrdinaryDualForm (n : ℕ) (a : levelOrdinaryDualForm (k := k) m d e n) :
    M →ₗ[Λ] (ModuleCat.restrictScalars (modPow k n)).obj (N n) :=
  ((ModuleCat.restrictScalars (modPow k n)).map (groupDualGerm (D n) q a)).hom.comp
    ((LinearMap.proj n).comp (M).subtype)

local notation "valueAt" => evaluateOrdinaryDualForm m d e f over root

/-- The scalar value of the original ordinary global sheaf map on the
given germ, before reconstructing the group-ring pairing. -/
abbrev ordinaryDualValue (n : ℕ) (a : levelOrdinaryDualForm (k := k) m d e n) (v : M) : R n :=
  scalarDualGerm (D n) q a (v.val n)

local notation "ordinary" => ordinaryDualValue m d e f over root

theorem evaluateOrdinaryDualForm_coeff (n : ℕ) (a : levelOrdinaryDualForm (k := k) m d e n)
    (v : M) (g : Multiplicative k) :
    (valueAt n a v : Level k n).coeff g = ordinary n a (MonoidAlgebra.of ℤ_[2] (Multiplicative k) g⁻¹ • v) := by
  let u := MonoidAlgebra.of ℤ_[2] (Multiplicative k) g⁻¹
  have red : modPow k n u = MonoidAlgebra.of (R n) (Multiplicative k) g⁻¹ := by
    change MonoidAlgebra.mapRingHom _ _ (MonoidAlgebra.single g⁻¹ 1) = MonoidAlgebra.single g⁻¹ 1
    rw [MonoidAlgebra.mapRingHom_single,map_one]
  change (groupDualGerm (D n) q a (v.val n)).coeff g = scalarDualGerm (D n) q a (modPow k n u • v.val n)
  rw [red]
  exact groupDualGerm_coeff (D n) q a (v.val n) g

private theorem ordinaryCompatible_groupValued
    (a : ∀ n, levelOrdinaryDualForm (k := k) m d e n)
    (compatible : ∀ i j (ij : i ≤ j) (v : M),
      ZMod.castHom (pow_dvd_pow 2 ij) (R i) (ordinary j (a j) v) = ordinary i (a i) v) :
    ∀ i j (ij : i ≤ j) (v : M), reduce k ij (valueAt j (a j) v) = valueAt i (a i) v := by
  intro i j ij v
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  let h := ZMod.castHom (pow_dvd_pow 2 ij) (R i)
  exact (MonoidAlgebra.coeff_mapRingHom h (valueAt j (a j) v : Level k j) g).trans
    ((congrArg h (evaluateOrdinaryDualForm_coeff m d e f over root j (a j) v g)).trans
      ((compatible i j ij _).trans (evaluateOrdinaryDualForm_coeff m d e f over root i (a i) v g).symm))

/-- Every compatible ordinary global family determines a unique integral
pairing, before choosing any character or embedding. -/
theorem coherentOrdinaryDualForms_lift (a : ∀ n, levelOrdinaryDualForm (k := k) m d e n)
    (compatible : ∀ i j (ij : i ≤ j) (v : M),
      ZMod.castHom (pow_dvd_pow 2 ij) (R i) (ordinary j (a j) v) = ordinary i (a i) v) :
    ∃! ℓ : M →ₗ[Λ] Λ, ∀ n v, modPow k n (ℓ v) = valueAt n (a n) v :=
  compatibleGermForms_lift m d e f over root _ (ordinaryCompatible_groupValued m d e f over root a compatible)

/-- The same vanishing for actual global functionals into the ordinary
finite coefficient lines. The functional at a level is recovered from
the ordinary functional on the translates, using the perfect group-ring
pairing. -/
theorem coherentOrdinaryDualForms_specialize_zero (large : 3 < p) (nt : ψ ≠ 1)
    (a : ∀ n, levelOrdinaryDualForm (k := k) m d e n)
    (compatible : ∀ i j (ij : i ≤ j) (v : M),
      ZMod.castHom (pow_dvd_pow 2 ij) (R i) (ordinary j (a j) v) = ordinary i (a i) v) :
    ∃! ℓ : M →ₗ[Λ] Λ, (∀ n v, modPow k n (ℓ v) = valueAt n (a n) v) ∧
      ∀ v, sp (ℓ v) = 0 := by
  apply compatibleGermForms_specialize_zero m d e f over root ι ψ large nt (fun n ↦ valueAt n (a n))
  · intro n g v
    let form := groupDualGerm (D n) q (a n)
    change form ((τ g v).val n) = form (v.val n)
    exact (congrArg (fun w ↦ form w) (coherentDualGermAction_level m d e RatFunc.X f over root b g v n)).trans
      (groupDualGerm_fixed (D n) q (a n) (AffineEtaleStalk.pointMap f g) (v.val n))
  · exact ordinaryCompatible_groupValued m d e f over root a compatible

end DimensionGrowth.FixedSquareEllipticOpen
