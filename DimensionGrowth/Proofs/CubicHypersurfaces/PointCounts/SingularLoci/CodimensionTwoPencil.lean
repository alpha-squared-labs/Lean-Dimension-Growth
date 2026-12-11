/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencilModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz

/-! A missing normal member leaves only one equation on the span
for singularity. The principal ideal theorem excludes this when
the singular locus has codimension two in the span. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {m n d : ℕ}

omit [CharZero k] [IsAlgClosed k] in
private theorem binaryComplement_axis {t : Vec k 2} (nt : t ≠ 0) :
    ∃ i : Fin 2, ∀ a : Vec k 2, t 0*a 0+t 1*a 1 = 0 → a i = 0 → ∀ j, a j = 0 := by
  by_cases zero : t 0 = 0
  · have nz : t 1 ≠ 0 := fun h ↦ nt (funext fun j ↦ by fin_cases j <;> assumption)
    refine ⟨0,fun a rel first j ↦ ?_⟩
    have last := (mul_eq_zero.mp (show t 1*a 1=0 by simpa [zero] using rel)).resolve_left nz
    fin_cases j <;> assumption
  · refine ⟨1,fun a rel last j ↦ ?_⟩
    have first := (mul_eq_zero.mp (show t 0*a 0=0 by simpa [last] using rel)).resolve_left zero
    fin_cases j <;> assumption

omit [CharZero k] in
/-- Every nonzero normal direction has a first polar nonzero on the
span. The dimension argument also covers an identically zero remaining
quadratic equation. -/
theorem codimensionTwoSpan_normalPolar {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k m →ₗ[k] Vec k n) (J : Vec k n →ₗ[k] Vec k m) (inv : ∀ x, J (L x) = x)
    (N : Vec k 2 →ₗ[k] Vec k n) (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n)
    (coords : ∀ x t, E (x,t) = L x+N t) (van : ∀ x, eval (L x) F = 0)
    (dim : affineDim (singularCone F) = d) (width : d+2=m)
    (t : Vec k 2) (nt : t ≠ 0) : ∃ x, eval (L x) (polar F (N t)) ≠ 0 := by
  classical
  by_contra! missing
  obtain ⟨i,detect⟩ := binaryComplement_axis nt
  let q := linearPullback L (polar F (N (Pi.single i 1)))
  have quadric : q.IsHomogeneous 2 := homogeneous_linearPullback L (cubicPolar_homogeneous hom _)
  let M := vanishingIdeal k ({0} : Set (Vec k m))
  have atZero : q ∈ M := by
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 q = 0
    rw [eval_zero]
    exact quadric.coeff_eq_zero (d:=0) (by simp)
  obtain ⟨P,prime,_,cut,lower⟩ := successiveCuts_dimension M [q]
    (fun g hg ↦ List.mem_singleton.mp hg ▸ atZero) ⊥ Ideal.isPrime_bot bot_le
  have inside (x : Vec k m) (hx : x ∈ zeroLocus k P) : L x ∈ singularCone F := by
    let a (j : Fin 2) := eval (L x) (polar F (N (Pi.single j 1)))
    have expand (u : Vec k 2) : eval (L x) (polar F (N u)) = u 0*a 0 + u 1*a 1 := by
      rw [evalPolar_directionCoordinates F N,Fin.sum_univ_two]
    have axis := detect a ((expand t).symm.trans (missing x))
      ((eval_linearPullback L x _).symm.trans (hx _ (cut q List.mem_cons_self)))
    have normal (u : Vec k 2) : eval (L x) (polar F (N u)) = 0 := by simp [expand,axis]
    have onSpan : ∀ z ∈ L.range, eval z F = 0 := by rintro _ ⟨y,rfl⟩; exact van y
    have tangent (y : Vec k m) : eval (L x) (polar F (L y)) = 0 :=
      polar_vanishes_on_subspace onSpan (LinearMap.mem_range_self L y) _ (LinearMap.mem_range_self L x)
    have full (v : Vec k n) : eval (L x) (polar F v) = 0 := by
      obtain ⟨⟨y,u⟩,rfl⟩ := E.surjective v
      rw [coords,eval_polar_eq_dot_gradient]
      change (L y + N u) ⬝ᵥ gradientAt F (L x) = 0
      rw [add_dotProduct,show L y ⬝ᵥ gradientAt F (L x) = 0 from (eval_polar_eq_dot_gradient ..).symm.trans (tangent y),
        show N u ⬝ᵥ gradientAt F (L x) = 0 from (eval_polar_eq_dot_gradient ..).symm.trans (normal u),zero_add]
    exact ⟨van x,fun j ↦ by simpa [polar,Pi.single_apply] using full (Pi.single j 1)⟩
  have small := linearImage_dimension_le (singularCone F) (zeroLocus k P) L J inside (fun x _ ↦ inv x)
  have dP : affineDim (zeroLocus k P) = ringKrullDim (Poly k m ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin,←dP] at lower
  have upper : (m : WithBot ℕ∞) ≤ d+1 := lower.trans (by
    simpa only [dim,List.length_singleton,Nat.cast_one] using add_le_add_left small (1 : WithBot ℕ∞))
  have : m ≤ d+1 := by exact_mod_cast upper
  omega

/-- An arbitrary maximal singular component of codimension two in its
own span supplies the pencil and the geometric rank-three condition
for every nonzero normal parameter. -/
theorem codimensionTwoSpan_geometricPencil (hilbert : Claim.quadraticIdealOfSpan)
    {F : Poly k n} (hom : F.IsHomogeneous 3) {Z : Set (Vec k n)}
    (component : maxSingularComponent F Z) (dim : affineDim (singularCone F) = d)
    (codim : d+4=n) (spanWidth : finrank k (Submodule.span k Z)+2=n) :
    ∃ P : Pencil k (finrank k (Submodule.span k Z)), P.hasModel F ∧ P.minRank 3 := by
  obtain ⟨L,J,inv,rangeL,image,span,dimension⟩ := spanCoordinates Z
  have width : d+2=finrank k (Submodule.span k Z) := by omega
  have zero := codimensionTwoSpan_restriction hilbert hom component dim L J inv image span dimension width
  have van (x) : eval (L x) F = 0 := (eval_linearPullback L x F).symm.trans (zero ▸ map_zero _)
  obtain ⟨N,E,coords⟩ := codimensionTwoSpan_frame L (Function.LeftInverse.injective inv) spanWidth
  obtain ⟨P,model,eq⟩ := codimensionTwoSpan_pencilModel hom L N E coords van
  refine ⟨P,model,fun t nt ↦ ?_⟩
  obtain ⟨x,active⟩ := codimensionTwoSpan_normalPolar hom L J inv N E coords van dim width t nt
  have sym : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  apply spanningQuadric_matrixRank (prime_linear_preimage component.2.1 inv image) span _ sym _ ⟨x,(eq t x).trans_ne active⟩
  intro y hy
  have grad : gradientAt F (L y) = 0 := funext (component.2.2.1 hy).2
  rw [eq,eval_polar_eq_dot_gradient,grad]
  simp [dot]

end DimensionGrowth
