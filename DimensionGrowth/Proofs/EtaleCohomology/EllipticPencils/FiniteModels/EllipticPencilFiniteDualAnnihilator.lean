/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilOrdinaryDualTransition

/-! A single integral group-ring element annihilates every ordinary
global dual functional at every finite precision, including forms which
do not lift to the next precision. It becomes a unit at the specified
nontrivial character. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

private def genericFieldDecidableEq (K : Type) [Field K] : DecidableEq (GenericPoint K) := inferInstance

private theorem pointTateAction_one {K : Type} [Field K] (W : WeierstrassCurve (RatFunc K))
    (g : GeometricGroup K) (fix : curveTateAction W g = 1) (a : DecidableEq (GenericPoint K)) :
    letI := a
    pointTateAction (E := GenericPoint K) W g = 1 := by
  obtain rfl : a = genericFieldDecidableEq K := Subsingleton.elim _ _
  exact fix

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
  (m d e : K) (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
    eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
  {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "F₀" => RatFunc K
local notation "Ω₀" => GenericPoint K
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (algebraMap K F₀ m)
  (algebraMap K F₀ d) (algebraMap K F₀ e) RatFunc.X)
local notation "b" => evaluationCompatibleBases (Ω := Ω₀) m d e RatFunc.X f over
local notation "M" => coherentDualGerms m d e RatFunc.X f over root b
local notation "I" => integralGermEquiv m d e RatFunc.X f over root b
local notation "act" => coherentDualGermAction m d e RatFunc.X f over root b
local notation "Λ" => Integral k
local notation "sp" => specialize k ι ψ
local notation "D" n => torsionTwistedDual m d e n k
local notation "L" n => levelOrdinaryDualForm (k := k) m d e n
local notation "ev" => evaluateOrdinaryDualForm m d e f over root
local notation "q" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap F₀ Ω₀) f))

/-- A geometric automorphism acts on the entire integral germ module
by one group element whose value at the chosen character differs from one. -/
theorem genericIntegralGerm_scalar (large : 3 < p) (nt : ψ ≠ 1) :
    ∃ (g : GeometricGroup K) (u : Λ), sp u ≠ 1 ∧ u ^ p = 1 ∧ ∀ v : M, act g v = u • v := by
  obtain ⟨g, nontriv, fixed⟩ := finiteCharacter_fixesTate large V _ (twoAdicLift_ne_one ι nt) z root
  let u : Λ := character (universal k ℤ_[2]) root g
  refine ⟨g,u,?_,?_,?_⟩
  · have hu : sp u = (character (twoAdicLift ι ψ) root g : Coeff) :=
      specialize_universal k ι ψ ((translation root g)⁻¹).toAdd
    exact fun h ↦ nontriv (Units.ext (hu.symm.trans h))
  · change (universal k ℤ_[2] ((translation root g)⁻¹).toAdd) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k p,
      zero_mul, AddChar.map_zero_eq_one]
  · let : DecidableEq Ω₀ := Classical.typeDecidableEq _
    let ρ := pointTateAction (E := Ω₀) V
    have fixed' : ρ g = 1 := pointTateAction_one V g fixed _
    have inv : ρ g⁻¹ = 1 := by
      have eq := map_mul ρ g g⁻¹
      rwa [mul_inv_cancel, map_one, fixed', one_mul, eq_comm] at eq
    intro v
    obtain ⟨ℓ, rfl⟩ := (I).surjective v
    change (I) (integralTwistedAction V root g ((I).symm ((I) ℓ))) = u • (I) ℓ
    rw [(I).symm_apply_apply, ← (I).map_smul]
    apply congrArg (I)
    change u • ℓ.comp (ρ g⁻¹) = u • ℓ
    rw [inv]
    rfl

include over root in
/-- The same annihilator works at all levels for every geometric ordinary
global sheaf morphism, without assuming any compatibility among them. -/
theorem levelOrdinaryDualForms_annihilator (large : 3 < p) (nt : ψ ≠ 1) :
    ∃ r : Λ, sp r ≠ 0 ∧ ∀ n (a : L n), scaleOrdinaryDualForm m d e n r a = 0 := by
  obtain ⟨g, u, nontriv, _, scalar⟩ := genericIntegralGerm_scalar m d e f over root ι ψ large nt
  refine ⟨u-1,by rwa [map_sub, map_one, sub_ne_zero],?_⟩
  intro n a
  apply evaluateOrdinaryDualForm_injective m d e f over root n
  apply LinearMap.ext
  intro v
  have fixed : ev n a (act g v) = ev n a v := by
    let form := groupDualGerm (D n) q a
    exact (congrArg (fun w ↦ form w) (coherentDualGermAction_level m d e RatFunc.X f over root b g v n)).trans
      (groupDualGerm_fixed (D n) q a (AffineEtaleStalk.pointMap f g) (v.val n))
  rw [scalar] at fixed
  rw [evaluateOrdinaryDualForm_scale, evaluateOrdinaryDualForm_zero]
  exact (congrArg (ev n a) (sub_smul u (1 : Λ) v)).trans (by rw [one_smul, map_sub, fixed, sub_self])

include over root in
/-- On group-ring-valued global sheaf morphisms the same translation
acts as the identity by precomposition at every finite precision. -/
theorem levelGlobalDualForms_translation (large : 3 < p) (nt : ψ ≠ 1) :
    ∃ u : Λ, sp u ≠ 1 ∧ u ^ p = 1 ∧ ∀ n (a : levelGlobalDualForm (k := k) m d e n),
      (modPow k n u • 𝟙 (D n)) ≫ a = a := by
  obtain ⟨g, u, nontriv, order, scalar⟩ := genericIntegralGerm_scalar m d e f over root ι ψ large nt
  refine ⟨u,nontriv,order,?_⟩
  intro n a
  let N := ModuleCat.of (Level k n) (Level k n)
  let Φ := Scheme.pointSmallEtale q
  let v := AffineEtaleStalk.pointMap f g
  apply genericStalkMap_injective q (pencilPoint_isGeneric m d e f over) (D n) _
    (P := fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := genericDualGerms_level_surjective m d e f over root n y
  have move : v.sheafFiber.app (D n) (x.val n) = modPow k n u • (x.val n) :=
    (coherentDualGermAction_level m d e RatFunc.X f over root b g x n).symm.trans
      (congrArg (fun w : M ↦ w.val n) (scalar x))
  apply (constantModuleGerm q N).toLinearEquiv.injective
  have stalk := moduleGerm_smul_identity (D n) q (modPow k n u) (x.val n)
  exact (congrArg (fun s ↦ (constantModuleGerm q N).hom s)
    (ConcreteCategory.congr_hom (Φ.sheafFiber.map_comp (modPow k n u • 𝟙 (D n)) a) (x.val n))).trans
    ((congrArg (fun w ↦ (constantModuleGerm q N).hom (Φ.sheafFiber.map a w)) (stalk.trans move.symm)).trans
      (globalFunctionalGerm_fixed (D n) q a v (x.val n)))

end DimensionGrowth.FixedSquareEllipticOpen
