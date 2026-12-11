/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision

/-! Compact character groups on the entire original affine curve. The
proper model is arbitrary, and the affine curve may have singular points. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

variable {k B : Type} [Field k] [Fintype k] [CommRing B] [IsDomain B] [Algebra k B]
    (r : B) {Y : Scheme.{0}} (j : Spec (.of B) ⟶ Y) [IsOpenImmersion j]
local notation "etB" => (finiteEtale_fibre k B r).1

/-- The top group of the regular character has its full binary precision.
All higher groups vanish, as does every finite nontrivial characteristic-two character in degree two. -/
def FourierCurveTopGroups : Prop :=
  (∀ (L : Type) [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L), ψ ≠ 1 → ∀ d : ℕ,
    Subsingleton (compactCohomology j (characterSheaf r etB ψ) (d+2))) ∧
  (∀ n, Nonempty (topTwistAdicLevel (k := k) r j n 2 ≃+ ZMod (2^n))) ∧
  ∀ n d, Subsingleton (topTwistAdicLevel (k := k) r j n (d+3))

/-- At any degree in which the regular groups are cyclic of the indicated
binary orders, the actual inverse system specializes to zero along every
nontrivial complex additive character. -/
theorem fourierAdic_specialize_of_cyclic (i : ℕ)
    (cyclic : ∀ n, Nonempty (topTwistAdicLevel (k := k) r j n i ≃+ ZMod (2^n)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (FiniteCoefficients.specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j i))) := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  have moved : FiniteCoefficients.specialize k ι ψ (universal k ℤ_[2] a) ≠ 1 := by
    rw [specialize_universal]
    intro eq
    exact ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  apply extendScalars_zero_of_fixedScalar _ _ moved
  let F := topTwistAdicDiagram (k := k) r j i
  intro x
  apply Concrete.limit_ext F
  intro t
  refine ((limit.π F t).hom.map_smul (universal k ℤ_[2] a) x).trans ?_
  let n := t.unop
  let z : moduleCohomology ((extensionByZero j (Level k n)).obj (levelSheaf r etB n)) i := limit.π F t x
  change modPow k n (universal k ℤ_[2] a) • z = z
  rw [show modPow k n (universal k ℤ_[2] a) = universal k (ZMod (2^n)) a from change_universal k _ a]
  exact twoPowerCyclic_character_fixed (cyclic n).some (universal k (ZMod (2^n))) odd a z

/-- The finite-level degree calculation suffices for the original transitions
on any chosen compactification and every complex character specialization. -/
theorem FourierCurveTopGroups.specialize (groups : FourierCurveTopGroups (k := k) r j)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (d : ℕ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (FiniteCoefficients.specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j (d+2)))) := by
  cases d with
  | zero =>
    exact fourierAdic_specialize_of_cyclic r j 2 groups.2.1 odd ι ψ nt
  | succ d =>
    apply (ModuleCat.extendScalars _).map_isZero
    apply (limit.isLimit _).isZero_pt
    apply (topTwistAdicDiagram (k := k) r j (d+3)).isZero_iff.mpr
    intro t
    exact ModuleCat.isZero_iff_subsingleton.mpr (groups.2.2 t.unop d)

variable {K A : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    [CommRing A] [IsDomain A] [Algebra k A] (φ : B →+* A)
    (scalars : ∀ x, φ (algebraMap k B x) = algebraMap k A x)
    (D : K[X]) (π : Spec (.of A) ⟶ parameterOpen D) [IsFinite π] [Etale π]
local notation "inc" => (Spec.map (CommRingCat.ofHom φ) : Spec (.of A) ⟶ Spec (.of B))
local notation "i" => (π ≫ (parameterCompactification K D).j).toNormalization
variable [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    [Finite {x : Spec (.of B) // x ∉ Set.range (Spec.map (CommRingCat.ofHom φ))}]
    (p : Y ⟶ Spec (.of K)) [IsProper p] (over : π ≫ parameterStructure D = (Spec.map (CommRingCat.ofHom φ) ≫ j) ≫ p)

include scalars over in
/-- Compare each character on the full original curve with its restriction to
the smooth chart on the normalization, for all commutative coefficient rings. -/
def fourierAffineCurve_characterEquiv {R : Type} [CommRing R] (ψ : AddChar k R) (d : ℕ) :
    compactCohomology j (characterSheaf r etB ψ) (d+2) ≃+
      compactCohomology i (characterSheaf (φ r) (finiteEtale_fibre k A (φ r)).1 ψ) (d+2) := by
  have : IsOpenImmersion (inc ≫ j) := IsOpenImmersion.comp inc j
  let F := characterSheaf r etB ψ
  let H := extensionByZero (inc ≫ j) R ⋙ sheafCompose Y.smallEtaleTopology
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} Y.smallEtaleTopology (d+2)
  let e := EndpointOrthogonality.characterPullback ψ φ scalars r (φ r) rfl
  exact (compactCohomology_cofiniteInterior inc j p F d).trans
    ((H.mapIso e).addCommGroupIsoToAddEquiv.trans
      (parameterCurve_compactModelEquiv (inc ≫ j) D π p over _ (d+2)))

include scalars over in
theorem fourierAffineCurve_topGroups_of_chart (nz : D ≠ 0) (odd : ringChar k ≠ 2)
    [IsDomain (Cover k (φ r))] : FourierCurveTopGroups (k := k) r j := by
  let e {R : Type} [CommRing R] (ψ : AddChar k R) (d : ℕ) :=
    fourierAffineCurve_characterEquiv (r := r) (j := j) (φ := φ) (scalars := scalars)
      (D := D) (π := π) (p := p) (over := over) ψ d
  refine ⟨?_,?_,?_⟩
  · intro L _ _ _ ψ nt d
    cases d with
    | zero =>
      have := topTwistCurve_character_compactSecond D nz (φ r) ψ π odd nt
      exact (e ψ 0).injective.subsingleton
    | succ d =>
      have := fourierCurve_finite_vanish_ge_three (φ r) D nz π odd L ψ d
      exact (e ψ (d+1)).injective.subsingleton
  · intro n
    exact ⟨(e (universal k (ZMod (2^n))) 0).trans (topTwistCurve_universalSecondDegree (k := k) (φ r) D nz π n)⟩
  · intro n d
    have := properCover_binary_H_ge_three (k := k) (φ r) D π d n
    exact ((e (universal k (ZMod (2^n))) (d+1)).trans
      (topTwistCurve_universalHigher (k := k) (φ r) D nz π n (d+1))).injective.subsingleton

end DimensionGrowth
