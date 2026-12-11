/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorConstructible
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Support of the normalized square in the original geometric frequency coordinates, including
each positive precision of the character order. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph Katz
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) {Λ : Type} [CommRing Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "W" => Spec (.of (Alg k))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "H" q => DerivedCategory.Plus.homologyFunctor (Sh) q
local notation "point" x => Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k (Alg k)) x))
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b
local notation "Γ" => etaleModuleGlobalSections.{0,0} Λ (W)

/-- Ordinary support on the algebraic-closure points, in degree i. -/
def vectorOrdinarySupport (X : DerivedCategory.Plus (Sh)) (i : ℤ) : Set (Vec (Alg k) m) :=
  {x | ¬ Subsingleton ((Γ).obj ((I (point x)).obj ((H i).obj X)))}

private theorem coordinate_neg (x : Vec (Alg k) m) :
    (point x) ≫ vectorNegation k m = (point (-x)) := by
  rw [vectorNegation,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.eval₂Hom _ x (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)) = _
    simp [MvPolynomial.algebraMap_eq]
  · intro i
    change MvPolynomial.eval₂Hom _ x (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)) = _
    simp [Pi.neg_apply]

variable [Fintype k] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "F" => normalizedVectorTransform k m Λ ψ B o j

include jl sum unit in
/-- In the original frequency coordinates, each ordinary support of the square is the inverse
image of the original support under `w ↦ -w`. -/
theorem normalizedVectorSquare_support (X : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (co : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((H q).obj X)) (i : ℤ) :
    vectorOrdinarySupport k m ((F).obj ((F).obj X)) i =
      (fun x ↦ -x) ⁻¹' vectorOrdinarySupport k m X i := by
  ext x
  have eq := normalizedVectorSquare_stalkCard k m ψ B o j jl sum unit X a n lo hi co i (point (-x))
  simp only [coordinate_neg,neg_neg,Functor.comp_obj] at eq
  change (¬ Subsingleton _) ↔ ¬ Subsingleton _
  apply not_congr
  constructor <;> intro h
  · exact (Nat.card_eq_one_iff_unique.mp (eq.symm.trans Nat.card_unique)).1
  · exact (Nat.card_eq_one_iff_unique.mp (eq.trans Nat.card_unique)).1

omit [Fintype k] in
private theorem dim_neg_preimage (S : Set (Vec (Alg k) m)) (j : ℤ) :
    dimAtMost ((fun x ↦ -x) ⁻¹' S) j ↔ dimAtMost S j := by
  let f : Vec (Alg k) m →ₗ[Alg k] Vec (Alg k) m := -LinearMap.id
  let T := (fun x ↦ -x) ⁻¹' S
  have fT (x) (hx : x ∈ T) : f x ∈ S := hx
  have fS (x) (hx : x ∈ S) : f x ∈ T := by simpa [f,T] using hx
  have inv (x) : f (f x) = x := by simp [f]
  have dim : affineDim T = affineDim S := le_antisymm
    (linearImage_dimension_le S T f f fT (fun x _ ↦ inv x))
    (linearImage_dimension_le T S f f fS (fun x _ ↦ inv x))
  have empty : T = ∅ ↔ S = ∅ := by
    constructor
    · intro h; exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (Set.eq_empty_iff_forall_notMem.mp h (f x)) (fS x hx)
    · intro h; exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (Set.eq_empty_iff_forall_notMem.mp h (f x)) (fT x hx)
  change (T = ∅ ∨ ∃ n : ℕ, affineDim T = n ∧ (n : ℤ) ≤ j) ↔ (S = ∅ ∨ _)
  simp only [empty,dim]

include jl sum unit in
/-- The normalized square preserves and reflects the upper middle-perverse
support inequalities in every geometric degree. -/
theorem normalizedVectorSquare_upperSupport_iff (X : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (co : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((H q).obj X)) :
    (∀ i, dimAtMost (vectorOrdinarySupport k m ((F).obj ((F).obj X)) i) (-i)) ↔
      ∀ i, dimAtMost (vectorOrdinarySupport k m X i) (-i) := by
  apply forall_congr'
  intro i
  rw [normalizedVectorSquare_support k m ψ B o j jl sum unit X a n lo hi co i]
  exact dim_neg_preimage k m _ _

/-- Support inversion at every positive precision of the original binary
order attached to a nontrivial complex character of an odd finite field. -/
theorem originalOrderVectorSquare_support (ι : Coeff →+* ℂ) (χ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : χ ≠ 1) (r : ℕ)
    (X : DerivedCategory.Plus (EtaleModules.{0,0} (characterOrderLevel ι χ (r+1)) (V)))
    (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (co : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule (characterOrderLevel ι χ (r+1))
      ((DerivedCategory.Plus.homologyFunctor _ q).obj X)) (i : ℤ) :
    let T := normalizedVectorTransform k m _ (originalOrderCharacter ι χ r) B (fourierOriginLift k) j
    vectorOrdinarySupport k m (T.obj (T.obj X)) i = (fun x ↦ -x) ⁻¹' vectorOrdinarySupport k m X i := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := finiteCharacterResidue ι χ
  let jl' : CompactificationOf (Over.mk (affineLineStructureMap k)) :=
    have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
    IsCofiltered.nonempty.some
  exact normalizedVectorSquare_support k m (originalOrderCharacter ι χ r) B (fourierOriginLift k) j jl'
    (originalOrderCharacter_sum c odd nt r) (originalOrder_cardUnit c odd r) X a n lo hi co i

end DimensionGrowth.Fourier
