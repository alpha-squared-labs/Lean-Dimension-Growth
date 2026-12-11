/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionGerms

/-! On the geometric generic fibre the nontrivial additive character
annihilates all invariant vectors in the realization of the actual
elliptic dual germs. In particular it annihilates every coherent family
whose components are germs of ordinary global sections. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve Opposite
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

def twistedTateDualWithDecidableEq {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (W : WeierstrassCurve F) (χ : Gal(Ω/F) →* Coeffˣ) (a : DecidableEq Ω) :=
  letI := a
  coefficientTwist (extendIntegral (pointTateAction (E := Ω) W)).dual χ

/-- The affine point group uses a test for equality of coordinates in its
addition law. Any two implementations on the same geometric field give
equivalent representations. -/
def twistedTateDualDecidableEquiv {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (W : WeierstrassCurve F) (χ : Gal(Ω/F) →* Coeffˣ) (a c : DecidableEq Ω) :
    (twistedTateDualWithDecidableEq W χ a).Equiv (twistedTateDualWithDecidableEq W χ c) := by
  obtain rfl := Subsingleton.elim a c
  exact Representation.Equiv.refl _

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
local notation "S" => Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e))
local notation "q" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap F₀ Ω₀) f))
local notation "b" => evaluationCompatibleBases (Ω := Ω₀) m d e RatFunc.X f over
local notation "M" => coherentDualGerms m d e RatFunc.X f over root b
local notation "D" n => torsionTwistedDual m d e n k
local notation "sp" => specialize k ι ψ
local notation "σ" => specializedDualGermAction m d e RatFunc.X f over root b ι ψ
local notation "𝓡" => specializedDualGermRepresentation m d e RatFunc.X f over root b ι ψ

attribute [local irreducible] fixedSquareDoubleCover QuarticDoubleCover.curve

private theorem zero_of_scalar_fixed {T : Type} [AddCommGroup T] [Module Coeff T]
    {a : Coeffˣ} (ha : a ≠ 1) {v : T} (eq : v = (a : Coeff) • v) : v = 0 := by
  have hz : ((a : Coeff)-1) • v = 0 := by rw [sub_smul,one_smul,← eq,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun h ↦ ha (Units.ext h)))

def genericDualGermRepresentationEquiv :
    letI := (sp).toAlgebra
    (𝓡).Equiv (coefficientTwist (extendIntegral (curveTateAction V)).dual (character (twoAdicLift ι ψ) root)) :=
  letI := (sp).toAlgebra
  (specializedDualGermRepresentationEquiv m d e RatFunc.X f over root b ι ψ).trans
    (twistedTateDualDecidableEquiv V (character (twoAdicLift ι ψ) root)
      (Classical.typeDecidableEq Ω₀) (inferInstance : DecidableEq Ω₀))

/-- Over arbitrary constant-field extensions, including the algebraic
closure of the original finite field, the actual specialized geometric
generic germs have no invariant vector for a nontrivial character. -/
theorem genericSpecializedDualGerm_fixed_eq_zero (large : 3 < p) (nt : ψ ≠ 1) :
    letI := (sp).toAlgebra
    ∀ x : Coeff ⊗[Integral k] M, (∀ g : GeometricGroup K, σ g x = x) → x = 0 := by
  let := (sp).toAlgebra
  intro x fixed
  let E := genericDualGermRepresentationEquiv m d e f over root ι ψ
  let ρ := extendIntegral (curveTateAction V)
  let χ := character (twoAdicLift ι ψ) root
  obtain ⟨g,non,triv⟩ := finiteCharacter_fixesTate large V _ (twoAdicLift_ne_one ι nt) z root
  have tr : ρ g = 1 := by
    change (curveTateAction V g).baseChange Coeff = 1
    rw [triv,LinearMap.baseChange_one]
  have inverse : ρ g⁻¹ = 1 := by
    have mul := map_mul ρ g g⁻¹
    rwa [mul_inv_cancel, map_one, tr, one_mul, eq_comm] at mul
  have dual : ρ.dual g = 1 := by rw [Representation.dual_apply, inverse]; rfl
  have action := Representation.IntertwiningMap.isIntertwining (𝓡) _ E.toIntertwiningMap g x
  change E (σ g x) = (coefficientTwist ρ.dual χ) g (E x) at action
  rw [fixed g] at action
  change (E) x = (χ g : Coeff) • ρ.dual g ((E) x) at action
  rw [dual] at action
  change E x = (χ g : Coeff) • E x at action
  apply (E).injective
  exact (zero_of_scalar_fixed non action).trans E.toLinearEquiv.map_zero.symm

/-- Coinvariants of the actual coherent-germ representation vanish over
each constant-field extension for the same nontrivial character. -/
theorem genericSpecializedDualGerm_coinvariants (large : 3 < p) (nt : ψ ≠ 1) :
    letI := (sp).toAlgebra
    Subsingleton (𝓡).Coinvariants := by
  let := (sp).toAlgebra
  let e := genericDualGermRepresentationEquiv m d e f over root ι ψ
  let τ := coefficientTwist (extendIntegral (curveTateAction V)).dual (character (twoAdicLift ι ψ) root)
  let : Subsingleton τ.Coinvariants := (twoAdicLift_tateCoinvariants large V ι ψ nt root).2
  let u := Representation.Coinvariants.map τ (𝓡) e.symm.toIntertwiningMap
  apply Function.Surjective.subsingleton (f := u)
  intro x
  obtain ⟨y,rfl⟩ := Representation.Coinvariants.mk_surjective (𝓡) x
  exact ⟨Representation.Coinvariants.mk τ (e y),congrArg (Representation.Coinvariants.mk (𝓡)) (e.symm_apply_apply y)⟩

/-- A compatible integral family represented at each level by an actual
global section specializes to zero for every nontrivial original-field
character. No vanishing is required on the universal trivial-character
summand. -/
theorem coherentGlobalSections_specialize_zero (large : 3 < p) (nt : ψ ≠ 1)
    (x : M) (global : ∀ n, ∃ s : (D n).obj.obj (op (baseObject (S))),
      globalSectionGerm (D n) (q) s = x.val n) :
    letI := (sp).toAlgebra
    (1 : Coeff) ⊗ₜ[Integral k] x = 0 := by
  let := (sp).toAlgebra
  apply genericSpecializedDualGerm_fixed_eq_zero m d e f over root ι ψ large nt
  intro g
  have fixed : coherentDualGermAction m d e RatFunc.X f over root b g x = x := by
    apply Subtype.ext
    funext n
    obtain ⟨s,hs⟩ := global n
    have hg := globalSectionGerm_fixed (D n) (q) (AffineEtaleStalk.pointMap f g) s
    exact (coherentDualGermAction_level m d e RatFunc.X f over root b g x n).trans
      ((congrArg (fun v ↦ (AffineEtaleStalk.pointMap f g).sheafFiber.app (D n) v) hs.symm).trans (hg.trans hs))
  change (1 : Coeff) ⊗ₜ[Integral k] (coherentDualGermAction m d e RatFunc.X f over root b g x) = _
  rw [fixed]

end DimensionGrowth.FixedSquareEllipticOpen

namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "i" => algebraMap k κ
local notation "F₀" => RatFunc κ
local notation "Ω₀" => GenericPoint κ
local notation "h" => algebraMap κ F₀
local notation "U" => FixedSquareEllipticOpen.Ring (i m) (i d) (i e)

/-- Evaluation of the same discriminant open over the algebraic closure of
the constants at its geometric generic parameter. -/
def geometricBaseEvaluation : U →+* F₀ :=
  ((factors_iff (i m) (i d) (i e) h RatFunc.X).mpr (geometricGeneric_elliptic m d e)).choose

omit [Fintype k] in
theorem geometricBaseEvaluation_over : (geometricBaseEvaluation m d e).comp (algebraMap κ[X] U) =
    eval₂RingHom h RatFunc.X :=
  ((factors_iff (i m) (i d) (i e) h RatFunc.X).mpr (geometricGeneric_elliptic m d e)).choose_spec

local instance geometricConstantsTwo : NeZero (2:κ) :=
  ⟨fun eq ↦ NeZero.ne (2:k) ((i).injective (by simpa only [map_ofNat,map_zero] using eq))⟩
local instance geometricConstantsThree : NeZero (3:κ) :=
  ⟨fun eq ↦ NeZero.ne (3:k) ((i).injective (by simpa only [map_ofNat,map_zero] using eq))⟩

variable {z : GenericPoint (Alg k)} (root : z ^ Fintype.card k - z =
  algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "f" => geometricBaseEvaluation m d e
local notation "hf" => geometricBaseEvaluation_over m d e
local notation "b" => evaluationCompatibleBases (Ω := Ω₀) (i m) (i d) (i e) RatFunc.X f hf
local notation "M" => coherentDualGerms (i m) (i d) (i e) RatFunc.X f hf root b
local notation "sp" => specialize k ι ψ

def geometricBaseDualGermRepresentation : letI := (sp).toAlgebra
    Representation Coeff (GeometricGroup κ) (Coeff ⊗[Integral k] M) :=
  specializedDualGermRepresentation (i m) (i d) (i e) RatFunc.X f hf root b ι ψ

local notation "𝓡" => geometricBaseDualGermRepresentation m d e root ι ψ
local notation "e₀" => genericDualGermRepresentationEquiv (i m) (i d) (i e) f hf root ι ψ

theorem geometricBaseDualGerm_rank : letI := (sp).toAlgebra
    Module.finrank Coeff (Coeff ⊗[Integral k] M) = 2 :=
  letI := (sp).toAlgebra
  (e₀).toLinearEquiv.finrank_eq.trans (geometricGeneric_ranks m d e).2.2

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- At an actual place of the geometrically based pencil, every finite
Swan conductor is zero and the infinity contribution is at most two. -/
theorem geometricBaseDualGerm_swan_point (large : 3 < p) (nt : ψ ≠ 1) (x : Point κ 2) :
    letI := (sp).toAlgebra
    upperSwan (extendedParameterPlace x) (𝓡) ≤ if x = kloostermanInfinity κ then 2 else 0 :=
  letI := (sp).toAlgebra
  (upperSwan_equiv (e₀) _).le.trans (pencilSwan_point large m d e ι ψ nt root x)

/-- The total Swan conductor is summed on the distinct geometric punctures
of the original discriminant, for the same module as the pointwise trace. -/
theorem geometricBaseDualGerm_swan_sum (large : 3 < p) (nt : ψ ≠ 1) :
    letI := (sp).toAlgebra
    ∑ x ∈ kloostermanPunctures (fixedSquareDiscriminant m d e), upperSwan (extendedParameterPlace x) (𝓡) ≤ 2 :=
  letI := (sp).toAlgebra
  (Finset.sum_congr rfl (fun x _ ↦ upperSwan_equiv (e₀) (extendedParameterPlace x))).le.trans
    (pencilSwan_sum large m d e ι ψ nt root)

end DimensionGrowth.FixedSquareEllipticOpen
