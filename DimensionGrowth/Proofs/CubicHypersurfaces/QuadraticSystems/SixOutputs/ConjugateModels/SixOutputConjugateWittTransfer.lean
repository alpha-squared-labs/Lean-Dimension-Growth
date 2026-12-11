/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittCoordinates

/-! After mixed terms have been absorbed by the five free coordinates, the
singular part of the original pair sum depends on the binary displacement
only through its quadratic value and its paired covector. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k]

/-- Replacing the binary quadratic form keeps the five polars, their
residual and the linear coefficient of the binary block. -/
def changeBinary (M : SixPolarBinaryModel k) (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A) : SixPolarBinaryModel k :=
  { M with matrix := A, symmetric := sym, nonsingular := unit }

private theorem noMixed_frequency (M : SixPolarBinaryModel k) (zero : ∀ i,M.mixed i=0)
    (h w : Vec k 2) (p : Vec k 3) (z : Vec k (3+2)) :
    M.binaryFrequency h w p z=(back z 1*(2*M.factor (front z+p))) • (M.matrix *ᵥ h)+w := by
  have vanish (x) : M.linearTerm x=0 := funext fun i ↦ by simp [linearTerm,zero]
  simp only [binaryFrequency,vanish,smul_zero,zero_add,smul_smul]

/-- The shared zero-rank trace is an exact equality over the finite field
in which both original sums are evaluated. -/
theorem zeroTransform_changeBinary [Fintype k] (M : SixPolarBinaryModel k) (zero : ∀ i,M.mixed i=0)
    (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A) (h w h' w' : Vec k 2)
    (value : quad M.matrix h=quad A h')
    (profile : ∀ a : k,a • (M.matrix *ᵥ h)+w=0 ↔ a • (A *ᵥ h')+w'=0)
    (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) :
    M.zeroTransform ψ p l v d h w=(M.changeBinary A sym unit).zeroTransform ψ p l v d h' w' := by
  let N := M.changeBinary A sym unit
  have zn : ∀ i,N.mixed i=0 := zero
  have domain : M.singularDomain p v h w=N.singularDomain p v h' w' := by
    ext z
    change (_ ∧ M.coefficient p z=0 ∧ M.binaryFrequency h w p z=0) ↔
      (_ ∧ N.coefficient p z=0 ∧ N.binaryFrequency h' w' p z=0)
    rw [noMixed_frequency M zero,noMixed_frequency N zn]
    exact and_congr_right' (and_congr_right' (profile _))
  have same (z) : M.constantPhase d h p l z=N.constantPhase d h' p l z := by
    have vanish (x) : M.linearTerm x=0 := funext fun i ↦ by simp [linearTerm,zero]
    have zeroDot (a w : Vec k 2) (eq : a=0) : dot a w=0 := eq ▸ zero_dotProduct _
    have tail (x) : M.tailValue h x=N.tailValue h' x := by
      change M.factor x*quad M.matrix h+dot (M.linearTerm x) h+_=M.factor x*quad A h'+dot (M.linearTerm x) h'+_
      rw [value,zeroDot _ _ (vanish x),zeroDot _ _ (vanish x)];rfl
    dsimp only [constantPhase];rw [tail];rfl

  rw [M.zeroTransform_phaseSum,N.zeroTransform_phaseSum,domain]
  simp only [phaseSum,same]

/-- When the displacement is nonzero the scalar multiple of its polar
covector suffices for the comparison, in either Witt class. -/
theorem zeroTransform_changeBinary_parallel [Fintype k] (M : SixPolarBinaryModel k) (zero : ∀ i,M.mixed i=0)
    (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A) (h h' : Vec k 2) (s : k) (nh : h≠0) (nh' : h'≠0)
    (value : quad M.matrix h=quad A h') (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) :
    M.zeroTransform ψ p l v d h (s • (M.matrix *ᵥ h))=
      (M.changeBinary A sym unit).zeroTransform ψ p l v d h' (s • (A *ᵥ h')) := by
  have nonzero (D : Mat k 2) (u : IsUnit D) {x : Vec k 2} (nx : x≠0) : D *ᵥ x≠0 := fun eq ↦
    nx (Matrix.mulVec_injective_iff_isUnit.mpr u (eq.trans (Matrix.mulVec_zero D).symm))
  apply M.zeroTransform_changeBinary zero A sym unit h _ h' _ value
  intro a
  simp only [←add_smul,smul_eq_zero,nonzero M.matrix M.nonsingular nh,nonzero A unit nh',or_false]

theorem zeroTransform_off_polarLine [Fintype k] (M : SixPolarBinaryModel k) (zero : ∀ i,M.mixed i=0)
    (h w : Vec k 2) (off : ∀ s : k,w≠s • (M.matrix *ᵥ h))
    (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) : M.zeroTransform ψ p l v d h w=0 := by
  have empty : M.singularDomain p v h w=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z mem
    have eq := mem.2.2
    rw [noMixed_frequency M zero] at eq
    exact off _ ((eq_neg_of_add_eq_zero_right eq).trans (neg_smul ..).symm)
  rw [M.zeroTransform_phaseSum,empty];simp [phaseSum]

/-- Replacing the binary form changes the full pair trace by at most twice
the dimension-two regular bound whenever the zero-rank profiles match. -/
theorem comparison_error : ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
    (M : SixPolarBinaryModel k) (A : Mat k 2) (sym : A.IsSymm) (unit : IsUnit A)
    (h w h' w' : Vec k 2) (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5),ψ≠1 → ringChar k≠2 →
    M.zeroTransform ψ p l v d h w=(M.changeBinary A sym unit).zeroTransform ψ p l v d h' w' →
    ‖(M.regularTransform ψ p l v d h w+M.zeroTransform ψ p l v d h w)-
      ((M.changeBinary A sym unit).regularTransform ψ p l v d h' w'+(M.changeBinary A sym unit).zeroTransform ψ p l v d h' w')‖
      ≤ C*residueSize k^6 := by
  obtain ⟨C,pos,high⟩ := regularTransform_dimension 2
  refine ⟨C+C,add_pos pos pos,?_⟩
  intro k _ _ M A sym unit h w h' w' ψ p l v d nt odd same
  let N := M.changeBinary A sym unit
  have maxdim := fiveTernary_twoEndpoint_dimension M.ternary.geometricModel (by decide) (extendVec (algebraMap k (Alg k)) p)
    (extendVec (algebraMap k (Alg k)) v)
  rw [same,add_sub_add_right_eq_sub]
  apply (norm_sub_le ..).trans
  exact (add_le_add (high k M ψ nt odd p l v d h w maxdim) (high k N ψ nt odd p l v d h' w' maxdim)).trans_eq (add_mul ..).symm

end DimensionGrowth.SixPolarBinaryModel

namespace DimensionGrowth.SixOutputConjugate
variable {k : Type} [Field k]

def splitModel (M : SixPolarBinaryModel k) := M.changeBinary (hyperbolic k) hyperbolic_symm hyperbolic_unit

def trace [Fintype k] (M : SixPolarBinaryModel k) (ψ : AddChar k ℂ) (p l : Vec k 3)
    (v d : Vec k 5) (h w : Vec k 2) : ℂ :=
  M.regularTransform ψ p l v d h w+M.zeroTransform ψ p l v d h w

end DimensionGrowth.SixOutputConjugate
